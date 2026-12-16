"""Check the whole candidate graph under the stated separation and nonedge bounds."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
import check

if __name__ == "__main__":
    check.verify(Path(__file__).with_name("whole.xz"))
