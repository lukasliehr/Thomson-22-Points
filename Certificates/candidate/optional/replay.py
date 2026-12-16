"""An independent bridge inside a large Gram ball with no common-count bounds."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check
import alignment

if __name__ == "__main__":
    alignment.verify()
    check.verify(Path(__file__).with_name("local.xz"), inner=True)
