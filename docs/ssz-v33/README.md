# V33 · Kritischer Vakuumzweig und die Schranke für den Fluss

Carmen Casu und Lino Casu, Forschungsansatz. KI-gestützte Formalisierung und Rechnung. [Prüfstatus](REVIEW.md) · [Lean](V33Flow.lean) · [Rückwärtsintegration](reverse.py).

## Vom Feld zur Barriere

Betrachtet wird eine klassische radiale Lösung auf ρ>0 mit ℓ,ρ₀>0. Setze u=−log(ρ/ρ₀), q=ρy′, b=ℓ exp(y)y′. Der Punkt bezeichnet d/du, der Strich d/dρ. Vorausgesetzt ist

    [ρ²(1+2ℓ² exp(2y)y′²)y′]′ = ℓ²ρ² exp(2y)y′⁴.

Der Fluss ist ρq(1+2b²). Aus ẏ=−q und b=ℓ exp(y)q/ρ folgt ḃ=b(1−q)+ℓ exp(y)q̇/ρ. Differentiation liefert q(1+2b²)−q̇(1+2b²)−4b²[q(1−q)+q̇]=q²b². Auflösen und Einsetzen ergibt

    q̇ = q[1+b²(3q−2)]/(1+6b²),
    (log b)̇ = [2−q+b²(4−3q)]/(1+6b²)   für q>0.

Die quadratische Energie ist bis auf einen positiven Faktor das Integral von q² exp(−u). Für endliche Energie ist das Integral von −∞ bis t eine nach oben beschränkte Stammfunktion E. Diese Form der Voraussetzung nutzt der Lean-Satz barrier. Er benötigt keine separate Annahme der Monotonie von q.

Erreicht q die Schwelle 2/3, ist die Ableitung dort und oberhalb positiv. Ein Vergleich mit der konstanten unteren Schranke verhindert jede Rückkehr. Ab einem späteren s gilt q(s)>2/3. Dann ist q̇ mindestens q(s) min(1,(3q(s)−2)/6)>0. Daher erreicht q den Wert 8/3. Von dort an gilt q̇≥q und die positive Energiedichte q² exp(−u) wächst monoton. E würde mindestens linear wachsen. Dieser Widerspruch beweist q<2/3.

In der [isotropen Metrik](../ssz-v32/README.md) gilt D=exp(y), R=ρ/D. Somit ist R′=(1−q)/D>1/(3D). Es gibt kein lokales Minimum von R bei positivem Radius. Lean prüft die Flussalgebra, den globalen Vergleich mit beschränkter Stammfunktion und die letzte Ungleichung. Die Übertragung der Feldgleichung und der Energie auf diese Voraussetzungen bleibt analytisch.

## Singulärer Zweig unter zusätzlichen Annahmen

Nehmen wir nun q>0 und y→−∞ im Zentrum an. Dann wächst log b mindestens mit Steigung 1/3. Schreibe

    q̇/q = (3q−2)/6 + (8−3q)/[6(1+6b²)].

Für jedes feste ε zwischen 0 und 2/3 ist der zweite Term schließlich kleiner als ε/4. Gerät q dann auf oder unter 2/3−ε, kann es die Schwelle nicht mehr nach oben passieren und fällt mindestens exponentiell mit Rate ε/4. Das ergäbe ein endliches Integral von q im Inneren, im Widerspruch zu ẏ=−q und y→−∞. Also q→2/3 und q̇→0.

Für δ=2/3−q und g=q(8−3q)/[6(1+6b²)] ist δ̇=qδ/2−g. Integration mit Faktor exp(−∫q/2) bis ins Unendliche liefert

    δ(u) = ∫₀^∞ g(u+t) exp(−∫ᵤ^{u+t} q(v)/2 dv) dt.

Es gilt g=O(b⁻²), b(u+t)≥b(u) exp(t/3). Damit δ=O(exp(−2u/3)). Nach Multiplikation mit b(u)² dominiert eine Konstante mal exp(−2t/3). Da (log b)̇→1/3 und b²g→1/9, konvergiert der skalierte Integrand gegen exp(−t)/9. Dominierte Konvergenz ergibt b²δ→1/9. Das begründet die Startnäherung der Numerik.

Integration von ẏ liefert y=(2/3)log(ρ/ρ₀)+C+O(ρ^(2/3)). Für C_D=exp(C)/ρ₀^(2/3) folgt D∼C_D ρ^(2/3), R∼ρ^(1/3)/C_D und s=∫₀^ρ dρ/D∼3R. In arealen Koordinaten gilt B=(1−q)⁻²→9 und A=D²∼C_D⁶ R⁴.

## Krümmung und Licht

In der Eigenabstandskomponente ds=dρ/D ist R_s=1−q und D_s/D=q/R. Für −D²dt²+ds²+R²dΩ² ergeben sich die vier unabhängigen orthonormalen Krümmungsterme bis auf Vorzeichen. Multipliziert mit R² lauten sie

    R² D_ss/D = 2q²−q−q̇ → 2/9
    R D_s R_s/D = q(1−q) → 2/9
    R R_ss = q̇ → 0
    1−R_s² → 8/9.

Die vierfache Summe ihrer Quadrate mit Multiplizitäten 1,2,2,1 ergibt R⁴ Kretschmann → 304/81. Lean prüft hier den Zahlenwert, nicht den Krümmungstensor. Radial gilt |dt/dρ|=D⁻²∼C_D⁻²ρ^(−4/3), also unendliche Koordinatenzeit. Für einen affinen Parameter mit positiver Erhaltungsgröße D² dt/dλ=Eγ folgt aus der Nullbedingung |dρ/dλ|=Eγ. Das Zentrum liegt bei endlichem affinem Abstand.

## Numerische Gegenprobe

Setze t=log b. Division der beiden Flussgleichungen führt zu dq/dt=q[1+exp(2t)(3q−2)]/[2−q+exp(2t)(4−3q)]. [60 Läufe](study.txt) variieren Verfahren, Start, Ende und Toleranz. Am äußeren Ende ergibt die Rechnung etwa 2,712474425 für b/q² und 0,368667070 für den Kehrwert. Aus q∼GM/ρ und b∼ℓGM/ρ² folgt die Interpretation als ℓ/(GM) bei entsprechender Fernfeldnormierung. Die Gleichsetzung mit der Plateaukonstante verlangt die Identifikation des Grenzfelds mit dem Minimierer. Bei V33 lag das Original noch nicht vor. [V34](../ssz-v34/README.md) enthält jetzt Skript und Wiederholung. Die neue Rechnung ist keine Wiederholung dieses Shootings und keine Intervallzertifizierung.

Weder die Existenz des angenommenen globalen singulären Minimierers noch die globale Defizitschranke oder die reguläre Materielösung unterhalb des Plateaus sind damit bewiesen. [T09 bleibt offen](../ssz-v31/README.md).

## Übergang zur Massenfamilie

Die Barriere des kritischen Zweigs setzt dessen Randverhalten voraus. [V36](../ssz-v36/README.md) startet stattdessen am räumlichen Unendlichen. Mit w=μ/ρ und p=−dy/dw werden q=wp und b=L exp(y) w²p. Aus der Fortsetzbarkeit für endliches w folgt kein kritischer Grenzwert bei w→∞.
