# SSZ V27 · Gerichtete Geometrie, Bindung und Plateau

**Carmen Casu und Lino Casu** sind die menschlichen Ideengeber der dokumentierten Forschungsansätze. KI-Systeme dienten der Forschungs- und Formalisierungsassistenz. V27 trennt die Modellversionen, eine analytische Beweisvorlage und die Konsequenzen der im Portal festgelegten Metrik. Keine empirische Bestätigung, kein Fit, keine Prioritätsbehauptung.

[Analytischer Plateau-Beweisentwurf](PLATEAU.md) · [Metrik und Bahnstruktur](METRIK.md) · [Prüfbericht](REVIEW.md) · [Lean-Typen](lean.txt)

## 1 · Warum die ursprünglichen Ziele nicht gemeinsam erfüllbar sind

Im [historischen Typ M0](../../forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean) bedeutet die Testklasse ContDiff ℝ ⊤ in dieser Mathlib-Version analytisch. Eine analytische Funktion mit kompaktem Träger auf dem zusammenhängenden Raum ℝ³ verschwindet identisch. Folglich prüft die schwache Gleichung nur 0=0. Sie erzwingt keine Beziehung zwischen Profil und eingetragenem Gradienten.

Wähle deshalb ein nichttriviales glattes kompaktes f, skaliere seine Amplitude mit exp(−3t/2) und setze y=−t auf seinem Träger, außerhalb mit kompaktem Auslauf. In M0 sind die eingetragenen Gradienten null zulässig. Die gewichtete Norm wächst wie exp(t), das gewichtete Potential fällt höchstens wie exp(−t), die beiden Feldenergien sind null. Damit ist das quartische Infimum ebenfalls null. [V27History.lean](V27History.lean) bindet den unbeschränkten Kollaps und die [formale Widerlegung von T06](../../forschung/abdeckung/dossiers/beweisversuche/M0/B02_widerlegung.lean) ein. Das historische Tor und sämtliche archivierten Erklärungen bleiben erhalten.

Die [produktive Fassung M1](../../forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/korrektur/SSZAnalyticTargets.lean) prüft gegen glatte kompakt getragene Funktionen mit ContDiff ℝ ∞. Die Namenräume sind getrennt. Die acht Anschlüsse in [V27Targets.lean](V27Targets.lean) haben die vollständigen M1-Typen ohne Zusatzprämissen. Sie verwenden existierende Beweise. Sie sind keine acht neuen Grundlagenbeweise und kein erfolgreicher Durchlauf des historischen M0-Tors.

| Ziel | M1-Beleg | Geltungsbereich |
|---|---|---|
| T01 flache Schwelle | M1FlatThreshold | Minimum auch am kritischen Wert, keines darunter |
| T02 Kollaps | M1T02 | jedes Q>0, Infimum null ohne Minimum |
| T03 und T05 | M1CapClosure | Existenz und Kompaktheit für positive Kappe und Ladung |
| T04 | M1FlatClosure | flache Kompaktheit gemäß Originaltyp der Korrektur |
| T06 | M1MorreyMixed und M1T06Schranke | strikt positive explizite Untergrenze |
| T07 und T08 | M1T08Closure | Existenz und Kompaktheit für hinreichend kleine positive Ladung |
| T09 | M1PlateauDeficit und [V27Plateau](V27Plateau.lean) | neues analytisches Argument, formaler Abschluss offen |

Die Nummern richten sich nach den Dossiers. Maßgeblich sind stets die Zielnamen. T09 steht separat vom achtteiligen historischen Gate.

## 2 · Echte Profile und Energien in M1

Schreibe ρ=|f|², m⋆²=m²−λ>0 und V(s)=m⋆²s+(λ/b)log(1+bs), mit m,λ,b,G,ℓ>0. Dann m⋆²s≤V(s)≤m²s für s≥0. Für die zwei reellen Komponenten von f gilt f∈H¹. Das reelle Feld y liegt in L⁶ mit schwachem Gradienten in L². Alle geforderten Energieintegrale müssen endlich sein, J muss positiv sein.

    J = ∫ exp(−4y)ρ,   T = ∫ |∇f|²,   U = ∫ exp(−2y)V(ρ)
    W₂ = ∫ |∇y|²/(8πG),   W₄ = ℓ²∫ exp(2y)|∇y|⁴/(8πG)
    E₂ = Q²/(4J)+T+U+W₂,   E₄ = E₂+W₄.

**Kollaps.** Wähle ψ glatt, kompakt getragen und nicht null, χ glatt, kompakt, 0≤χ≤1 und gleich eins auf dem Träger von ψ. Für r=exp(−L), f=ψ(x/r), y=−Lχ(x/r) sind alle Zulässigkeitsbedingungen direkt erfüllt. Die Substitution x=rξ gibt

    J = exp(L) ∫ |ψ|²,    T = exp(−L) ∫ |∇ψ|²,
    U = exp(−L) ∫ V(|ψ|²),   W₂ = L² exp(−L) ∫ |∇χ|²/(8πG).

Damit fällt E₂ gegen null, während der Ladungsterm für jedes einzelne zulässige Paar positiv ist. Die Skalen- und Zulässigkeitssätze stehen in M1T02.

**Quartische Untergrenze.** Mit z=exp(y/2) gilt exp(2y)|∇y|⁴=16|∇z|⁴. Für h=(1−z)₊ gilt |∇h|≤|∇y|/2 und |∇h|⁴≤exp(2y)|∇y|⁴/16. Die schwache Kettenregel folgt hier aus der global Lipschitz-stetigen abgeschnittenen Funktion. Zudem h≤|y|/2. Durch Mittelung auf einer Kugel vom Radius r sind der Mittelwert durch C r^(−1/2)‖h‖₆ und die Abweichung durch C r^(1/4)‖∇h‖₄ beschränkt. Optimierung und Sobolev ergeben ‖h‖∞³≤C‖∇h‖₂‖∇h‖₄². Dies erklärt die Skala. Die konkrete Konstante folgt aus der strengeren vorhandenen M1-Beweiskette mit ihrer glatten Majorante. Unterhalb E₀ ist z≥1/2 fast überall, also U≥m⋆²J/16. Minimierung von Q²/(4J)+m⋆²J/16 ergibt

    inf E₄ ≥ min{ℓ/(288√3 G), m⋆ Q/4} > 0.

[V27Bounds.lean](V27Bounds.lean) prüft den vollständigen Infimumstyp einschließlich der expliziten Konstante.

**Strikte Bindung.** Wähle ∫|ψ|²=Q/(2m) und setze f=R^(−3/2)ψ(x/R), y=−αχ(x/R)/R. Dann J=exp(4α/R)Q/(2m), T=R⁻²∫|∇ψ|² und U≤exp(2α/R)mQ/2. Mit C_G=∫|∇χ|²/(8πG)>0 erhält man W₂=C_G α²/R und W₄≤ℓ²α⁴∫|∇χ|⁴/(8πG R⁵). Für festes α liefert Taylor

    E₄ ≤ mQ + (C_G α²−mQα)/R + O(R⁻²).
    C_G α²−mQα = C_G(α−mQ/(2C_G))²−m²Q²/(4C_G).

Die Wahl α=mQ/(2C_G) minimiert den führenden Koeffizienten. Für großes R gilt auch α/R<cap. Damit sind beide strikten Tests erfüllt. Im Kappenmodell folgt aus y≥−cap zusätzlich U≥m⋆² exp(−2cap)J und somit E₂≥m⋆ exp(−cap)Q. Die quadratische Optimierung und die Bindungsaussagen sind formal geprüft. Die konkreten früheren Testfamilien werden unverändert importiert. Bindung allein beweist keine Existenz.
