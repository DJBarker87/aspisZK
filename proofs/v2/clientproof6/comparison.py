"""Specialise the checked comparison without changing its probability space."""
from pathlib import Path

out = Path("proof6/src")
old = Path("proof5/src/ClientFiveBound15.lean").read_text()
text = "import ClientFiveBound15\nimport WorkerEquivalence\nimport ConstructedSecrets\nimport CopyClasses\nimport MonoIso\n"
text += old[old.index("noncomputable section"):old.index("  exact encodedComparison")]
text = text.replace(
    "(families y j)",
    "(ClientProof.Round.madeBlockEquations (args y j) (ok y j) (pay y j) (fields y j) (after y j) D)",
)
text = text.replace(
    "(links y j)",
    "(ClientProof.Round.madeBlockLinks (args y j) (ok y j) (pay y j) (fields y j) (after y j))",
)
text = text.replace("    (after : ∀ x j, Construction.Request.correctTree (pay x j))\n", "")
text = text.replace(
    "    (families : ∀ x j, Construction.Auxiliary.Blocks (Wire.statement (pay x j)).statement D (Construction.made (args x j) (ok x j)))\n"
    "    (links : ∀ x j, Construction.Auxiliary.BlockLinks (Wire.statement (pay x j)).statement (Construction.made (args x j) (ok x j)))",
    "    (after : ∀ x j, Construction.Request.correctTree (pay x j))",
)
text = text.replace(
    'local notation "lanes"',
    'local notation "families" => (fun x j => ClientProof.Round.madeBlockEquations (args x j) (ok x j) (pay x j) (fields x j) (after x j) D)\n'
    'local notation "links" => (fun x j => ClientProof.Round.madeBlockLinks (args x j) (ok x j) (pay x j) (fields x j) (after x j))\n'
    'local notation "lanes"',
)
text = text.replace("theorem clientFive", """theorem clientSix
    (std : ClientProof.Seeded.ZeroizingNewTransparent)
    (agree : ClientProof.Iso.ClientProverAgreement)""")
text = text.replace("jobs : ∀ x z j s i, Workspace.readyJobs (H x z) w",
                    "calls : ∀ x z j s i, Workspace.requiredCalls (H x z)")
text = text.replace(
    "    (suffix : ∀ x z j s i, ClientProof.Seeded.continuing (H x z) w\n"
    "      (st x j) (tr x j) lo hi (block (attemptSeed (H x z) s i)))\n",
    "",
)
text += """  exact clientFive e keys D pay args ok fields families links client extra lo hi other io mode w
    plans cb new published after
    (fun x z j s i => (Workspace.workerIff _ _ new _ _ _).mpr (calls x z j s i))
    (fun x z j s i => ClientProof.Seeded.resumeBoth _ _ _ _ _ _ std _
      (ClientProof.Iso.reservedSuffix_of_agree agree _ _ new _ _ _ _ large small _ (calls x z j s i)))
    large small budget

#print axioms clientSix
end V2.Coupling.Fifteen
"""
(out/"ClientSixBound15.lean").write_text(text)

