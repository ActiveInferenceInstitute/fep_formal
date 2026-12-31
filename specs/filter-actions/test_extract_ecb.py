"""Check the ECB projection offline, including errors that could shift the split."""

import hashlib
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parent))

import extract_ecb as ecb


def extract_text(text: str) -> bytes:
    with TemporaryDirectory() as root:
        archive = Path(root) / "rates.zip"
        with ZipFile(archive, "w") as raw:
            raw.writestr("eurofxref-hist.csv", text)
        return ecb.extract(archive)


class ProjectionTests(unittest.TestCase):
    def test_archive_projection(self) -> None:
        panel = ecb.PANEL.read_bytes()
        self.assertEqual(hashlib.sha256(panel).hexdigest(), ecb.DIGEST)
        lines = panel.decode("ascii").splitlines()[1:]
        rows = ["Date,GBP,other,USD,", "2025-01-03,N/A,N/A,N/A,"]
        for line in reversed(lines):
            day, usd, gbp = line.split(",")
            rows.append(f"{day},{gbp},N/A,{usd},")
        rows.append("2023-12-29,N/A,N/A,N/A,")
        self.assertEqual(extract_text("\r\n".join(rows)), panel)

    def test_invalid_rates_and_duplicate_dates(self) -> None:
        for value in ["", "0", "-1", "NaN", "N/A", "1e0", "inf", "2\n2024-01-02,1,2"]:
            with self.subTest(value=value), self.assertRaises(ValueError):
                extract_text(f"Date,GBP,USD\n2024-01-02,1,{value}\n")
        for header in ["Date,GBP,GBP,USD", "Date,JPY,USD"]:
            with self.subTest(header=header), self.assertRaises(ValueError):
                extract_text(f"{header}\n2024-01-02,1,2\n")


if __name__ == "__main__":
    unittest.main()
