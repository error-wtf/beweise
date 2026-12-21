# M1_BoundedExtraction — Lokale f.ü.-Diagonalfolge unter `L^∞`-Feldschranke (T09)

- **Lean-Datei:** [`beweisversuche/T09_Vorarbeiten/M1BoundedExtraction.lean`](../../../../abdeckung/dossiers/beweisversuche/T09_Vorarbeiten/M1BoundedExtraction.lean)
- **Zugehöriges Ziel:** **T09** (`FinitePlateauTarget`, **OPEN / in Arbeit**)
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, 0 `sorry`, Axiome laut `#print axioms`: `[propext, Classical.choice, Quot.sound]`. *(Lokal geprüft; noch nicht in `forschung/module.json` / zentralem Nanoda-Replay registriert.)*

## Mathematischer Inhalt

Dieses Modul verallgemeinert die lokale f.ü.-Extraktion aus `M1CapClosure.lean` von gedeckelten Feldern (`-cap ≤ y ≤ 0`) auf beliebige gleichmäßige `L^∞`-Schranken `|y_n| ≤ L` f.ü.:

- `exists_local_ae_subseq_of_Linf_bound`: Für jede Folge `y : ℕ → SegmentProfile` mit
  - `∀ n, ∀ᵐ x, |(y n).y x| ≤ L` (`L > 0`),
  - `∀ n i, ∫ (y n).grad i ^ 2 ≤ G_max` (`G_max > 0`),
  - schwacher $L^2$-Konvergenz `(y n).grad i ⇀ gLim i`,
  existieren eine streng monotone Teilfolge `ψ` und ein Grenzprofil `yLim : SegmentProfile` mit
  - `y (ψ k) → yLim` f.ü. auf $\mathbb{R}^3$ (Cantor-Diagonalisierung über Kugeln $B(0, R+1)$ und `M1H1Compactness.h1_tight_weak_implies_strong_L2` auf `radialMask`-Abschneidungen),
  - `yLim ∈ L⁶(ℝ³)` (Fatou auf `ENNReal.ofReal (y^6)`),
  - Identifikation des schwachen Gradienten (`yLim.grad i =ᵐ gLim i`).

## Grenzen

Dieser Baustein löst T09 noch nicht. Es fehlen weiterhin die uniforme Defizitschranke und die uniforme untere Feldschranke für subkritische Folgen.
