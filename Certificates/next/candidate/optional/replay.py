"""Smaller case-2 certificate using the exact angle identities."""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from check import check_graph,Checker
from cut import verify

if __name__=="__main__":
    verify()
    check_graph()
    Checker(HERE/"case2.xz",2).check()
