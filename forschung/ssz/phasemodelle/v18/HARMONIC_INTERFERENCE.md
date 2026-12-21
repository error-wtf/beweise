# V17/V18 – Geometry from Harmonic Interference

> **Forschungsnotiz, 21.12.2026.** Aus der Nutzernachricht übernommen und redaktionell geordnet. Keine Autorenfreigabe, keine empirische Bestätigung und kein neuer Lean-Kernel-Nachweis. Die endlichen algebraischen Kontrollen sind reproduzierbar; offene physikalische Schlussfolgerungen bleiben ausdrücklich offen.

## 1. Bezug zum vorhandenen Bestand

Die Grundidee kehrt die Reihenfolge von V16 um:

\[
\boxed{\text{Phasenzustände}\longrightarrow\text{Korrelationen}\longrightarrow\text{relative Geometrie}}.
\]

Vorhanden sind [V17 `PhaseRelations`](../v17/PhaseRelations.lean), [V18 `AlternatingMode`](AlternatingMode.lean) und das im Replay registrierte Modul [`D069_V18.Detektor`](../../../teile/D069_V18/Detektor.lean). Letzteres enthält bereits die Gram-Matrix, die stetige Kurve \(\theta\mapsto(\cos\theta,\sin\theta,\cos2\theta)\), ihre 2π-Periodizität ohne Selbstüberschneidung im Periodenfenster und die lineare Unabhängigkeit der drei Koordinatfunktionen. Maßgeblich für den Verifikationsstatus ist allein die aktuelle [Replay-Quittung](../../../belege/quittung.json), nicht diese Notiz.

Die in der Nachricht genannten ZIP-, PDF- und SHA-256-Prüfungen wurden hier **nicht** wiederholt, weil das bezeichnete Paket nicht Bestandteil dieser Änderung ist.

## 2. Vier Phasen und drei Moden

Für die Phasen \(0,\pi/2,\pi,3\pi/2\) seien

\[
f(\theta)=\cos\theta,\qquad g(\theta)=\sin\theta,\qquad h(\theta)=\cos2\theta.
\]

Auf den vier diskreten Zuständen gilt punktweise

\[
\boxed{h=f^2-g^2},\qquad fg=0,\qquad f^2+g^2=1.
\]

Die Werte sind:

| Phase | \(f\) | \(g\) | \(h\) |
|---|---:|---:|---:|
| \(0\) | 1 | 0 | 1 |
| \(\pi/2\) | 0 | 1 | −1 |
| \(\pi\) | −1 | 0 | 1 |
| \(3\pi/2\) | 0 | −1 | −1 |

Die drei Moden sind auf diesen vier Zuständen linear unabhängig. Das bedeutet **nicht**, dass sie drei unabhängig veränderliche kontinuierliche Koordinaten beschreiben. Die stetige Kurve hat weiterhin nur einen Parameter.

## 3. Harmonische Tetraeder-Einbettung

Die neue Konstruktion der Nachricht ist

\[
\boxed{\mathbf n(\theta)=\frac1{\sqrt3}
\begin{pmatrix}\sqrt2\cos\theta\\\sqrt2\sin\theta\\\cos2\theta\end{pmatrix}}.
\]

An den vier Phasenpositionen entsteht dadurch eine normierte Tetraederkonfiguration:

\[
\boxed{\mathbf n_i\cdot\mathbf n_i=1,\qquad
\mathbf n_i\cdot\mathbf n_j=-\frac13\quad(i\ne j)}.
\]

Die zugehörige Gram-Matrix ist

\[
G=\frac43P,\qquad P=I_4-\frac14J_4,\qquad P^2=P,\qquad \operatorname{tr}P=3.
\]

Daraus folgt algebraisch \(\operatorname{spec}(G)=(0,4/3,4/3,4/3)\). Dies ist ein dreidimensionaler **relativer Zustandsraum**, noch kein Nachweis physikalischer Raumachsen.

## 4. Reproduzierbare endliche Kontrolle

[`tools/v18_harmonic.py`](../../../../tools/v18_harmonic.py) rechnet ausschließlich mit `fractions.Fraction`. Die Wurzel 2 wird nicht approximiert; in den Skalarprodukten wird ihr Quadrat exakt durch 2 ersetzt.

```sh
python3 -IB tools/v18_harmonic.py
python3 -IB -m unittest discover -s tests -p 'test_v18_harmonic.py' -v
```

Geprüft werden zwölf punktweise Quadraturidentitäten, die 16 Gram-Einträge, vier zyklisch verschobene 4×4-Kreuz-Grammatrizen mit zusammen 64 Einträgen, die Projektoreigenschaften und ein nichtverschwindendes 3×3-Minor der Moden \(f,g,h\). Das Ergebnis ist `FINITE_EXACT_CHECK_ONLY`: ein endlicher exakter Rechentest, kein Lean-Beweis und keine physikalische Validierung.

## 5. Offene Schritte für ein späteres V18-Paket

| Forschungsziel | Status in dieser Notiz |
|---|---|
| Vier fundamentale Phasen | Ausgangspunkt |
| Zwei ursprüngliche Quadraturen | Algebraisch dargestellt |
| Dritte Mode als zweite Harmonische | Endlich exakt kontrolliert; vorhandene Lean-Teile gesondert registergeführt |
| Tetraedrische Zustandsgeometrie | Endlich exakt kontrolliert; keine neue Lean-Formalisierung in dieser Änderung |
| Gerichtete Phasenfortschaltung | Nicht neu bewiesen |
| Physikalische Messbarkeit der dritten Mode | **OFFEN** |
| Emergenz physikalischer Raumachsen | **OFFEN** |
| Verbindung zur Raumzeitmetrik | **OFFEN** |

Ein späteres V18-Archiv muss Herkunft, unveränderte Originale, vollständige Lean-Typen, transitive Axiome und einen frischen Replay gesondert nachweisen. Aus \(h=f^2-g^2\) allein folgt weder eine physikalische Raumrichtung noch eine Raumzeitmetrik.
