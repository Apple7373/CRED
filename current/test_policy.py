"""No graph processing. Check routing and simulate subprocess calls."""
import contextlib
import io
import json
import os
import subprocess
import unittest
from unittest.mock import patch
import ticket


class TicketPolicy(unittest.TestCase):
    def test_denominator(self):
        for d in (10, 100, 1000, 9999, 10001, 10002, 10003, 10004, 10005, 20000):
            self.assertEqual(ticket.parameters(d), (512, 384))
        self.assertEqual(ticket.parameters(10000), (4096, 256))
        for d in (False, 0, -1, "10000", 0.0001):
            with self.assertRaises(ValueError):
                ticket.parameters(d)

    def test_real_cli_in_plan_mode_only(self):
        out = io.StringIO()
        args = ["ticket.py", "--plan", "--memory", "CTR",
                "0:1000:20:space", "0:10000:20:space", "0:10:20:space"]
        with patch("sys.argv", args), patch("ticket.subprocess.run") as run:
            with contextlib.redirect_stdout(out):
                self.assertEqual(ticket.main(), 0)
            run.assert_not_called()
        a, b = json.loads(out.getvalue())["batches"]
        self.assertEqual(a["program"], "512-384/ticketbatch_mem")
        self.assertEqual(b["program"], "4096-256/ticketbatch_mem")
        self.assertEqual(a["tasks"], [args[4], args[6]])
        self.assertEqual(b["tasks"], [args[5]])

    def test_separate_builds(self):
        cases = ["0:10000:20:q", "0:1000:40:q", "0:10000:20:pair.b",
                 "0:1000:20:init", "0:10001:20:mix.p", "0:1000:20000:big.a"]
        batches = ticket.plan(cases)
        with patch.dict(os.environ, {"R14_STATIC": "stage.txt", "R14_OUT": "out"}):
            with patch("ticket.subprocess.run") as run:
                run.return_value = subprocess.CompletedProcess([], 0)
                self.assertEqual(ticket.launch("USA", batches), 0)
                self.assertEqual(run.call_count, 2)
                for call, tag, indexes in zip(run.call_args_list,
                        ("4096-256", "512-384"), ([0, 2], [1, 3, 4, 5])):
                    args, kw = call
                    self.assertEqual(ticket.Path(args[0][0]).parts[-2:], (tag, "ticketbatch"))
                    self.assertEqual(args[0][1:], ["USA"] + [cases[j] for j in indexes])
                    self.assertTrue(kw["env"]["R14_OUT"].endswith(tag))
                    self.assertEqual(kw["env"]["R14_STATIC"], "stage.txt." + tag)
                    self.assertEqual(kw["env"]["R14_REV"], "density-" + tag)

    def test_bad_den_is_rejected(self):
        for spec in ("0:0:20:q", "0:1e4:20:q", "0:0.0001:20:q", "0:10000:20"):
            with self.assertRaises(ValueError):
                ticket.plan([spec])


if __name__ == "__main__":
    unittest.main()
