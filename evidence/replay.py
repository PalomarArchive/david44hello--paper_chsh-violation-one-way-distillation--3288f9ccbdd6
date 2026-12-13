#!/usr/bin/env python3
"""Recompute the finite witnesses from scratch and compare the recorded outputs."""
# version 0.10 · Standalone reproduction in a unique temporary folder. Python 3.11+ standard library.
import argparse
from hashlib import sha256
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


def execute(folder,stem,*arguments):
    command=[sys.executable,"-B",stem+".py",*arguments]
    completed=subprocess.run(command,cwd=folder,capture_output=True)
    if completed.returncode or completed.stderr:
        raise RuntimeError((stem,completed.returncode,completed.stdout[-800:],completed.stderr))
    return completed.stdout


def save(folder,stem,content):
    path=folder/(stem+".out")
    path.write_bytes(content)
    print("Exit status 0",sha256(content).hexdigest(),path.name,flush=True)


def reproduce(folder):
    for name in ("profile_rational","profile_high_rational","identities"):
        save(folder,name,execute(folder,name,"--test"))
    execute(folder,"profile_decimal","--test")
    execute(folder,"profile_decimal","--threads","1","--out","scratch")
    digest=sha256((folder/"profile_decimal.py").read_bytes()).hexdigest()
    save(folder,"profile_decimal",(folder/"scratch"/digest/"bounds.txt").read_bytes())
    save(folder,"compare_profiles",execute(folder,"compare_profiles","--test")+b"Exit status 0\n")


def main():
    parser=argparse.ArgumentParser()
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--test",action="store_true")
    mode.add_argument("--save",type=Path)
    args=parser.parse_args()
    source=Path(__file__).resolve().parent
    if args.save:
        args.save.mkdir(exist_ok=False)
    with TemporaryDirectory(dir=source) as scratch:
        folder=Path(scratch)
        for stem in ("profile_rational","profile_high_rational","profile_decimal","compare_profiles","identities"):
            shutil.copyfile(source/(stem+".py"),folder/(stem+".py"))
        reproduce(folder)
        for result in folder.glob("*.out"):
            if args.save:
                shutil.copyfile(result,args.save/result.name)
            elif result.read_bytes()!=(source/result.name).read_bytes():
                raise ValueError("different output for "+result.name)
    print("PASS fresh reproduction" if args.save else "PASS exact replay of all five outputs")


if __name__=="__main__":
    main()
