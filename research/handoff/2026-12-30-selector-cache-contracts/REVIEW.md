# Outreach Quest: selector-cache research note, review handoff

Scope: public source only. Source contributions are merged CSLib Frontier #17580 and #17643; the new sharpness arguments are analytic, not new Lean proofs. The exact finite Python replay passes for n=0,...,7. See manuscript and evidence. This is not a proof of P versus NP and is not an external submission.

Review checklist:
- Independently check each proof and its collision/closure hypotheses.
- Compare against all prior manuscripts and existing literature; confirm a material new contribution rather than splitting or relabeling an old result.
- Confirm author accountability and the contribution and AI-assistance disclosures before publication.
- Formalize the three exact contract statements in Lean if a formal venue requires it; run a fresh exact-head build, audit axioms, and obtain exact target fit before any upstream PR.
- For alphaXiv AI Track use the dedicated MCP submission path only; the authenticated session did not expose that capability. Leave existing drafts alone.
- For Zenodo apply current repository policy for AI-assisted and human-conducted research; do not attest human review or conduct before confirmed.
- Adapt to a venue's current instructions, exclusivity, prior-publication, licensing, and formatting requirements; do not submit duplicate or unsolicited out-of-scope contributions.
- Reproduce `python replay.py | cmp - evidence.json`; render PDF with `python render.py` (ReportLab dependency).
- Preserve all sources, evidence and acknowledgments. No new lease, paid compute, submission, independent review, or reward claimed by this handoff.

Canonical point writer: existing hourly PR Watch dispatcher. Award only validated events based on live receipts.
