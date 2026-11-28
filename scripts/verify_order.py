"""Build against the pinned project lock and report every axiom of the order results."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

def verify(project, evidence, cache):
    lock=json.loads((project/"lake-manifest.json").read_bytes())
    pin=next(r["rev"] for r in lock["packages"] if r["name"]=="mathlib")
    toolchain=(project/"lean-toolchain").read_text().strip()
    assert pin=="0df444a360eaa60ab8c11dca51a86af692955474" and toolchain=="leanprover/lean4:v4.33.1"
    packages=cache/".lake/packages"
    for pkg in lock["packages"]:
        actual=subprocess.check_output(["git","-C",packages/pkg["name"],"rev-parse","HEAD"],text=True).strip()
        if actual!=pkg["rev"]: raise ValueError(pkg["name"]+" differs from lock")
    lake=Path.home()/".elan/toolchains/leanprover--lean4---v4.33.1/bin/lake"
    env=dict(os.environ,PATH=str(lake.parent)+os.pathsep+os.environ["PATH"],LEAN_NUM_THREADS="2")
    sources={name:(project/"DecisionQuotient"/name).read_bytes()
             for name in ("OrderBarrier.lean","ReverseOrderBarrier.lean")}
    code="\n".join(b.decode() for b in sources.values())
    names=["DecisionQuotient.OrderBarrier."+n for n in re.findall(r"^theorem (\w+)",code,re.M)]
    assert names and not re.search(r"\b(sorry|admit|axiom|native_decide)\b",code)
    evidence.mkdir()
    with tempfile.TemporaryDirectory(dir=Path.home(),prefix="order-check-") as temp:
        root=Path(temp)
        for name in ("DecisionQuotient.lean","lakefile.toml","lake-manifest.json","lean-toolchain"):
            shutil.copyfile(project/name,root/name)
        shutil.copytree(project/"DecisionQuotient",root/"DecisionQuotient")
        (root/".lake").mkdir()
        (root/".lake/packages").symlink_to(packages,target_is_directory=True)
        (root/"Check.lean").write_text("import DecisionQuotient\n"+"".join("#print axioms "+n+"\n" for n in names))
        for label,args in (("build",["--old","--wfail","build"]),("axioms",["env","lean","-j1","-DwarningAsError=true","Check.lean"])):
            log=evidence/(label+".log")
            with log.open("x") as out:
                run=subprocess.run([lake,*args],cwd=root,env=env,stdout=out,stderr=subprocess.STDOUT,
                                   stdin=subprocess.DEVNULL,timeout=360)
            data=log.read_text()
            if run.returncode or re.search(r"(?:^|\s)(?:error|warning):",data,re.M):
                raise RuntimeError(data[-6500:])
    axioms={n:[a.strip() for a in raw.split(",") if a.strip()] for n,raw in
            re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",data)}
    assert set(axioms)==set(names) and all(set(a)<={"propext","Classical.choice","Quot.sound"} for a in axioms.values())
    (evidence/"verified.json").write_text(json.dumps(dict(sources={k:sha256(b).hexdigest() for k,b in sources.items()},mathlib=pin,
        toolchain=toolchain,axioms=axioms,warnings=0,pins=3),indent=2,sort_keys=True)+"\n")
    print(len(names),"kernel-checked results")

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ("project","evidence","cache"): ap.add_argument(k,type=Path)
    a=ap.parse_args()
    verify(a.project.resolve(),a.evidence.resolve(),a.cache.resolve())
