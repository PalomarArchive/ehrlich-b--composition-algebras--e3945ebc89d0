#!/usr/bin/env python3
"""Diff theorem statements between two lean4export ndjson dumps.

Replays the Comparator's statement check: ConstantVal equality on (name,
levelParams, type), where Lean's `Expr ==` (Expr.eqv) ignores binder names
and binder info. Reports at two levels:

  eqv    - what the Comparator sees; a diff here reproduces its rejection
  strict - binder names/info included, for context on hygiene leaks

Usage: diff_export.py challenge.export solution.export Thm.Name [Thm.Name ...]
Exits 1 iff some listed theorem differs at eqv level (or is missing).
"""
import json, sys
sys.setrecursionlimit(1000000)

def load(path, wanted):
    names = {0: ()}
    levels = {0: ("zero",)}
    exprs = {}
    thms = {}
    with open(path) as f:
        f.readline()  # meta line
        for line in f:
            o = json.loads(line)
            if "in" in o:
                i = o["in"]
                if "str" in o:
                    names[i] = names[o["str"]["pre"]] + (o["str"]["str"],)
                else:
                    names[i] = names[o["num"]["pre"]] + (str(o["num"]["i"]),)
            elif "il" in o:
                i = o.pop("il"); levels[i] = o
            elif "ie" in o:
                i = o.pop("ie"); exprs[i] = o
            elif "thm" in o or "axiom" in o:
                t = o.get("thm") or o.get("axiom")
                nm = ".".join(names.get(t["name"], ()))
                if nm in wanted:
                    thms[nm] = t
    return names, levels, exprs, thms

class Env:
    def __init__(self, path, wanted):
        self.names, self.levels, self.exprs, self.thms = load(path, wanted)
        self.lmemo = {}
    def name(self, i):
        return ".".join(self.names[i])
    def level(self, i):
        if i in self.lmemo: return self.lmemo[i]
        o = self.levels[i]
        if o == ("zero",): r = "0"
        elif "succ" in o: r = "(s " + self.level(o["succ"]) + ")"
        elif "param" in o: r = "?" + self.name(o["param"])
        else:
            k = "max" if "max" in o else "imax"
            v = o[k]
            kids = v if isinstance(v, list) else [v["lhs"], v["rhs"]]
            r = "(" + k + " " + " ".join(self.level(x) for x in kids) + ")"
        self.lmemo[i] = r
        return r

def sig(env, o, strict):
    if "bvar" in o: return ("bvar", (o["bvar"],), [])
    if "sort" in o: return ("sort", (env.level(o["sort"]),), [])
    if "const" in o:
        c = o["const"]
        return ("const", (env.name(c["name"]), tuple(env.level(u) for u in c["us"])), [])
    if "app" in o:
        a = o["app"]; return ("app", (), [a["fn"], a["arg"]])
    if "lam" in o or "forallE" in o:
        k = "lam" if "lam" in o else "forallE"
        l = o[k]
        attrs = (env.name(l["name"]), l["binderInfo"]) if strict else ()
        return (k, attrs, [l["type"], l["body"]])
    if "letE" in o:
        l = o["letE"]
        attrs = (env.name(l["name"]), l.get("nondep")) if strict else (l.get("nondep"),)
        return ("letE", attrs, [l["type"], l["value"], l["body"]])
    if "proj" in o:
        p = o["proj"]; return ("proj", (env.name(p["typeName"]), p["idx"]), [p["struct"]])
    if "natVal" in o: return ("lit", ("nat", o["natVal"]), [])
    if "strVal" in o: return ("lit", ("str", o["strVal"]), [])
    if "mdata" in o:
        m = o["mdata"]
        return ("mdata", (json.dumps(m.get("data"), sort_keys=True),), [m["expr"]])
    return ("UNKNOWN", (json.dumps(o, sort_keys=True),), [])

def compare(envC, envS, iC, iS, strict, memo, path, diffs, cap=25):
    if (iC, iS) in memo or len(diffs) >= cap: return
    memo.add((iC, iS))
    oC, oS = envC.exprs[iC], envS.exprs[iS]
    sC, sS = sig(envC, oC, strict), sig(envS, oS, strict)
    if sC[0] != sS[0] or sC[1] != sS[1] or len(sC[2]) != len(sS[2]):
        diffs.append((path, sC[:2], sS[:2]))
        return
    step = sC[0] + ("(" + str(sC[1][0])[:60] + ")" if strict and sC[1] else "")
    labels = {"app": ["fn", "arg"], "lam": ["ty", "body"], "forallE": ["ty", "body"],
              "letE": ["ty", "val", "body"], "proj": ["struct"], "mdata": ["e"]}
    for lab, cC, cS in zip(labels.get(sC[0], []), sC[2], sS[2]):
        compare(envC, envS, cC, cS, strict, memo, path + "/" + step + "." + lab, diffs, cap)

def main():
    chal, sol, targets = sys.argv[1], sys.argv[2], sys.argv[3:]
    wanted = set(targets)
    C, S = Env(chal, wanted), Env(sol, wanted)
    bad = False
    for t in targets:
        tc, ts = C.thms.get(t), S.thms.get(t)
        if tc is None or ts is None:
            print(f"{t}: MISSING (challenge={tc is not None}, solution={ts is not None})")
            bad = True
            continue
        lpC = [C.name(i) for i in tc["levelParams"]]
        lpS = [S.name(i) for i in ts["levelParams"]]
        verdicts = []
        if lpC != lpS:
            verdicts.append(f"levelParams MISMATCH {lpC} vs {lpS}")
            bad = True
        for strict in (False, True):
            diffs = []
            compare(C, S, tc["type"], ts["type"], strict, set(), "", diffs)
            lvl = "strict" if strict else "eqv"
            if diffs:
                verdicts.append(f"{lvl}: {len(diffs)}+ diffs")
                if not strict:
                    bad = True
                for p, a, b in diffs[:5]:
                    print(f"  [{lvl}] PATH: {p[-500:]}")
                    print(f"     challenge: {str(a)[:300]}")
                    print(f"     solution : {str(b)[:300]}")
            else:
                verdicts.append(f"{lvl}: identical")
        print(f"{t}: " + " | ".join(verdicts))
    sys.exit(1 if bad else 0)

main()
