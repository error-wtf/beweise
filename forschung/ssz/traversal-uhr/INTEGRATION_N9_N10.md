# Integration: Das relativistische Quellenmodell erfüllt N9 und beantwortet N10

Stand 04.12.2026. Verbindet die Theorieentwicklung (SSZ_THEORIEENTWICKLUNG_20261115, N9/N10, D4-Konstruktionsraum) mit dem Quellenmodell (LAUE_KONSISTENZ.md, KG_EMT.md). Rollen: INTEGRATOR. Labels wie im Programm.

## 1. Die Konstruktionsbedingungen aus dem Programm [KONTROLLIERT: Zitate]

- **N9 [HERGELEITET, maschinell]** (D3/D4_XI_KOPPLUNGSKANDIDATEN.md:32): „Die natürliche Klasse lokaler Ξ-Gesetze … ist **diffusiv** … **keinen Lichtkegel**. Ein Generator, dessen Geometrie-Freiheitsgrad Gravitation als Ausbreitungsfeld tragen soll, **muss hyperbolisch sein** (zweite Zeitableitung/Wellengleichung für Ξ …)."
- **N10 [HERGELEITET]** (D4:34): „Unter Fluss-Erhaltung erzwingt reine Segmentzahl-Erhaltung **Flachheit**; nicht-triviale Geometrie erfordert zwingend eine **Quellregel q(r)**. Die D3-Lücke … verengt sich damit … auf: **„Wer ist Segmentquelle?"** — und die Traversal-Linie (Ladung→ζ→1/r) ist der einzige dokumentierte Implementierungsansatz."
- Konstruktionsraum (D4:43 ff.): (1) hyperbolische Ξ-Dynamik (Ξ-Wellengleichung mit lokaler Quelle q(r)), (2) ζ↔Ξ-Übernahme, (3) Verwerfung „Ξ als dynamisches Feld".

## 2. Was das Quellenmodell leistet [HERGELEITET; Nachweise in KG_EMT.md]

- **N9 erfüllt:** Der Vermittler gehorcht einer Wellengleichung □Ξ = (g/2)·T^μ_μ (Spur-Kopplung, KG_EMT §5) — hyperbolisch, mit Lichtkegel; die statische Gleichung ist −ΔΞ = (g/2)T^μ_μ. Der N9-Vorbehalt (D4:39: „ein hyperbolischer Kandidat (Ξ-Wellengleichung) ist NICHT durch N9 ausgeschlossen — das ist der nächste Konstruktionsraum") ist damit eingelöst: Konstruktionsraum (1). N9 selbst ist seit dem 04.12.2026 für Gesetz D (Diffusion Ξ_{t+1} − Ξ_t = +Σ_j c_j(Ξ_{x+δ_j} − Ξ_x), c_j ≥ 0) in Lean bewiesen (FirstOrderCone.lean, `diffusion_*`; die Antidiffusion ist separat formalisiert, `antiDiffusion_*` — siehe README, Korrektur 04.12.2026).
- **N10 beantwortet — Kandidat:** „Wer ist Segmentquelle?" → die Spur des Materie-Energie-Impuls-Tensors (bei Laue: ∫T^μ_μ = −E). Das ist die einzige Quelle, die universelle Kopplung liefert (KG_EMT §5: δE = (g/2)δΞ·E exakt; |Ψ|²-Kopplung verfehlt E um 15–100 %). Segmentzahl allein (|Ψ|²) wäre N10s „reine Segmentzahl-Erhaltung" = Flachheit — konsistent mit dem No-Go in §5.
- **Traversal-Linie (Ladung→ζ→1/r) = statischer Sektor:** Die Green-Funktion der statischen Ξ-Gleichung −ΔΞ = q ist G = 1/(4π|x|); Ξ = G∗q. Die 1/r-Struktur der Traversal-Linie ist also kein unabhängiges Postulat, sondern der statische Sektor der hyperbolischen Ξ-Gleichung mit Quelle — N9 und N10 werden von EINEM Modell bedient.
- **Konstruktionsraum (3) analysiert:** Modell A (Ξ algebraisch = Segmentbelegung, KG_EMT §7) ist die „Verwerfung des dynamischen Felds" — horizontfrei, beschränkt für gκ ≤ m²κ′, mit gebundenen Zuständen oberhalb kritischer Ladung (§9), aber ohne universelle Kopplung (No-Go bleibt). Damit ist der D4-Raum vollständig durchgerechnet: (1) erfüllt N9/N10 unter der Spur-Kopplungs-Hypothese; (3) funktioniert nur als beschränktes, nicht-universelles Modell.

## 3. Was NICHT hergeleitet ist [OFFEN]

- Der Übergang Walk → Feldtheorie: die ψ-Gleichung folgt aus der Dispersionsrelation (θ(Ξ) = Massenkopplung, KG_EMT §3); die Rückwirkung — warum Ξ der Spur von T folgt und woher die Sättigung/der Stabilisator kommt — ist Hypothese („Aktivität = Energiedichte", „Belegung = Unitarität"). N10s Quellregel ist damit lokalisiert (Spur), aber nicht aus der Segmentdynamik abgeleitet. Präzisierung 04.12. (zweiter Durchgang, walk_continuum.py): auf Gleichungsebene kommt bei Ξ-Gradienten eine spinabhängige Ableitungskopplung ℏ²c α′σ_y hinzu, die das Quellenmodell nicht enthält — der Übergang ist damit schärfer gefasst (Dispersionsebene ja, Gleichungsebene nur für L_m ≫ λ_C), aber nicht geschlossen.
- Keine Geometrie (SSZ-05): D = 1/(1+Ξ) ist im Quellenmodell nicht an die Metrik gekoppelt; PPN-Werte des P0-Referenzmodells (β = 5/2, γ = 1) sind nicht reproduziert.
- Kein Existenzsatz, keine volle Stabilität (§8/§9: nur Dilatationsmodus, nur Variationsfamilie).
