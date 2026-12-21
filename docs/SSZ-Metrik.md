# V25 · Uhrenrate, Trägheit und Phasenmetrik

[Lean-Bezug in V25](https://github.com/error-wtf/beweise/tree/5f7014d1f53a94b043330aad0f8b407edcf15f6b/forschung/ssz/phasemodelle/v25) · [Symbolische Rechnung](../tools/check_ssz_metric.py)

Am selben Raumzeitpunkt gelte D(0) = A > 0. Die Ableitungen beziehen sich auf die Koordinatengeschwindigkeit v. Mit der kanonischen Wirkung L = −mc²D und p = ∇ᵥL definieren wir bei v = 0

    hᴹ = (A/m) ∂p/∂v = −Ac² Hessᵥ D
    hᴰ = −(c²/2) Hessᵥ(D²) = −Ac² Hessᵥ D − c² ∇ᵥD ∇ᵥDᵀ.

## Gemeinsame Metrik und messbare Abweichung

Für vier Phasen mit räumlicher Ableitung J sei P = I − 11ᵀ/4, G = k² Jᵀ P J/4. Der Umrechnungsfaktor k muss unabhängig kalibriert werden. G ist positiv definit genau bei Rang drei von PJ. Eine gemeinsame Phase fällt weg. Die Trennung in gemeinsame und relative Mode legt noch keine innere und äußere Segmentierung fest.

Mit r = ∇ᵥD(0) ergibt die Produktregel am Ruhepunkt

    hᴹ − hᴰ = c² r rᵀ.

Das gilt auch für höhere Geschwindigkeitsterme. `python3 tools/check_ssz_metric.py` (mit SymPy) prüft das allgemeine Taylorpolynom zweiter Ordnung von D² symbolisch. Statisch genügt r = 0 für die Gleichheit von Uhr und Trägheit. Der Phasenweg verlangt zusätzlich Hessᵥ(D²)(0) = −2G/c². Wer G bereits in die Wirkung einsetzt, prüft Konsistenz. Für eine unabhängige Herleitung müsste die Segmentierungsdynamik diesen Koeffizienten vorgeben.

Für ds² = −A²c²dt² + 2 bᵀdx dt + dxᵀh dx gilt r = −b/(Ac²). In statischen Schwarzschild-Koordinaten außerhalb des Horizonts ist b = 0 und h hat die Diagonale ((1−2GM/(Rc²))⁻¹, R², R²sin²θ). Bei Kerr in Boyer-Lindquist-Koordinaten trägt der gemischte Zeit-Azimut-Term bei, soweit Koordinatenruhe zeitartig ist. Dann muss von hᴹ der Term bbᵀ/(A²c²) abgezogen werden. Im isotropen schwachen Feld ist der PPN-Abgleich auf Gᵢⱼ = (1 + 2γU/c²)δᵢⱼ + O(c⁻⁴) zu richten. Ein SSZ-Wert von γ folgt hieraus noch nicht.

Ein Test bei identischer Zeitkoordinate und unabhängiger Impulsmessung wäre, ob hᴹ − hᴰ positiv semidefinit mit Rang höchstens eins ist und entlang r liegt. Eine signifikante zweite Eigenrichtung widerlegt die gemeinsame skalare Wirkung unter den Annahmen. Dies ist keine SSZ-spezifische Vorhersage. Für den Phasentest k an einem Referenzpunkt fixieren und die restlichen Richtungen und Orte ohne Nachkalibrierung vergleichen.

Der Torusschritt mit Eigenwert φ² liefert pro Iteration die logarithmische Streckung 2 log φ auf der instabilen Eigenlinie der Überlagerung. Auf dem Torus gibt es daraus keinen eindeutigen Spiralradius. Selbst bei konstanter Eigenzeit Δτ pro Schritt bliebe die Rate 2 log φ / Δτ von einer zusätzlichen Uhrannahme abhängig. Eine physikalische Schrittzeit oder Zuordnung der beiden Eigenlinien zu innerer und äußerer Segmentierung ist nicht hergeleitet.

## Konkreter Kerr-Test

Mit x⁰ = ct, μ = GM/c², Rotationsparameter a und ρ² = R² + a² cos²θ gilt g₀φ = −2μRa sin²θ/ρ² und A² = −g₀₀ = 1 − 2μR/ρ². Für A² > 0 ist die einzige zusätzliche Komponente g₀φ²/A² im φφ-Eintrag. A bezeichnet hier die Rate einer koordinatenruhenden Uhr. Die Rechnung ist an der stationären Grenzfläche A = 0 nicht zulässig.

Das Skript prüft die Tensoridentitäten für vorgegebene Metrikkoeffizienten sowie den Grenzwert a = 0. Der PPN-Test verwendet den isotropen Schwarzschild-Faktor (1 + U/(2c²))⁴ mit positivem U. Die lineare Entwicklung liefert γ = 1 für diese GR-Referenz. Weder Einsteins Feldgleichungen noch ein SSZ-Wert für γ werden damit bewiesen.
