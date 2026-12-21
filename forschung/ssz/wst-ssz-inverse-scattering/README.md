# WST–SSZ – Emergent Geometry through Phase Interference, Traversal and Inverse Scattering

> **Forschungsentwurf, 21.12.2026.** Direkt aus den Nutzernachrichten in den Integrationsstand übernommen. Keine Autorenfreigabe, keine Lean-Verifikation dieses Programms und keine experimentelle Bestätigung. Etablierte Referenzrechnung, vorhandene formale Bausteine, SSZ-Hypothesen und neue Vorhersagen werden getrennt geführt.

## 1. Forschungsfrage

Kann eine relationale, phasenbasierte Wechselwirkungsstruktur zwischen physikalischen Körpern und Signalen jene effektive Geometrie hervorbringen, die makroskopisch als Raumzeit beschrieben wird?

Der Ansatz verbindet:

- die Wave Signal Theory (WST) mit Teilchen, Signal und Wechselwirkung,
- den SSZ-Core mit relativen Phasen und Segmentierung,
- Traversal-Funktionale und Phasenakkumulation,
- Rutherford-artige Streuung sowie Eikonal-Näherung und Laufzeitdifferenzen,
- inverse Rekonstruktion optischer Geometrie.

Die zentrale methodische Umkehrung lautet:

\[
\text{Segmentierung}\to\text{Metrik}\to\text{Beobachtung}
\]

wird ergänzt durch

\[
\text{Beobachtung}\to\text{effektive Geometrie}\to\text{Bedingungen an die Segmentierung}.
\]

## 2. Vorhandene, gesondert nachgewiesene Bausteine

- [Zwei Laufzeiten und die Grenzen inverser Streuung](../../../docs/V25-Laufzeiten-und-Streuung.md): Sagnac-/Rapiditätsalgebra, Aberration, Rutherford-Querschnitt, Abel-artige Umkehrung und numerische Grenzen.
- [`SagnacAberration.lean`](../phasemodelle/v25/SagnacAberration.lean) und [`InverseScattering.lean`](../phasemodelle/v25/InverseScattering.lean): registrierte Lean-Module; ihr Status ergibt sich ausschließlich aus der [Quittung](../../belege/quittung.json).
- [`tools/v25_optics.py`](../../../tools/v25_optics.py): numerische synthetische Kontrollen, kein allgemeiner Beweis.
- [V18 – Geometry from Harmonic Interference](../phasemodelle/v18/HARMONIC_INTERFERENCE.md): separate Notiz zu Phasenmoden und relativer Zustandsgeometrie.

Diese Verweise machen das neue Programm nicht bereits bewiesen.

## 3. Relationale Zustandsgraphen und Traversal

Ein mathematischer Kandidat ist ein gewichteter Graph \(G=(V,E,w,\phi)\). Für einen Pfad \(\Gamma\) werden getrennt definiert:

\[
\mathcal T[\Gamma]=\sum_{(i,j)\in\Gamma}w_{ij},\qquad
\Phi_\Gamma=\sum_{(i,j)\in\Gamma}\phi_{ij}.
\]

Ein SSZ-Kandidat für die Gewichte ist

\[
w_{ij}=w_{ij}^{(0)}(1+\Xi_{\mathrm{in},ij})(1+\Xi_{\mathrm{out},ij}).
\]

**Offene Voraussetzung:** Ein struktureller Traversal-Aufwand ist nicht automatisch physikalische Zeit. Die operationale Abbildung auf messbare Eigenzeit muss unabhängig hergeleitet werden.

Für kohärente Signale wird zusätzlich

\[
\mathcal A(A,B)=\sum_{\Gamma:A\to B}a_\Gamma e^{i\Phi_\Gamma},\qquad
I(A,B)=|\mathcal A(A,B)|^2
]

angesetzt. Eine kürzeste-Wege-Rechnung allein reproduziert keine Interferenz. Ob die Pfade tatsächlich durch ein Teilchen, ein elektromagnetisches Signal oder eine andere Dynamik realisiert werden, ist offen.

## 4. Phase, Laufzeit und Ablenkung

Im nichtdispersiven Eikonal-Modell wird eine relative Streuphase \(\chi(b)=\omega\Delta T(b)\) betrachtet. Mit der in der Nachricht gewählten Vorzeichenkonvention gilt für kleine Winkel

\[
\alpha(b)=-\frac1k\frac{d\chi}{db}
=-c\frac{d\Delta T}{db},\qquad k=\frac\omega c.
\]

Die Schwarzschild-Referenz \(\Delta T(b)-\Delta T(b_*)=-(4GM/c^3)\ln(b/b_*)\) liefert darin \(\alpha=4GM/(bc^2)\). Das ist eine Referenzrechnung unter ihren Voraussetzungen, keine Herleitung dieser Laufzeit aus SSZ. Bei Dispersion müssen Phasen- und Gruppenlaufzeit getrennt werden.

## 5. Inverse Rekonstruktion und Identifizierbarkeit

Die geplante Kette ist:

\[
Q(\theta)=\frac{d\sigma}{d\Omega}
\longrightarrow\alpha(b)
\longrightarrow F(\rho)
\longrightarrow d\ell_{\mathrm{opt}}^2
\longrightarrow K_{\mathrm{opt}}.
\]

Die Pfeile gelten nur unter zusätzlichen Bedingungen:

1. Aus \(Q\) folgt \(b(\theta)\) auf einem monotonen Einzelast erst mit einem Randwert; bei Mehrfachästen sind alle Beiträge zu summieren.
2. Die Abel-artige Inversion benötigt Regularität, asymptotische Flachheit, Monotonie des äußeren optischen Radius und ausreichende Abklingbedingungen.
3. Nullgeodäten bestimmen nur die optische Geometrie bis auf die konforme Mehrdeutigkeit.
4. Mit einer unabhängig räumlich zugeordneten Uhrenrate \(D(\rho)\) können auf invertierbaren Abschnitten \(r=\rho D\), \(A=D^2\) und \(B\) rekonstruiert werden.
5. Die getrennte Bestimmung von \(\Xi_{\mathrm{in}}\) und \(\Xi_{\mathrm{out}}\) folgt aus dem Produkt der Uhrenraten allein nicht.

Am Photonenring verliert der einfache äußere Abel-Zweig seine reguläre Invertierbarkeit; Mehrfachumläufe erfordern eine erweiterte Behandlung.

## 6. Mikro- und makroskopischer Vergleich

Zwei unabhängige Wege sollen verglichen werden:

\[
g_{\mu\nu}^{\mathrm{micro}}\overset{?}{=}g_{\mu\nu}^{\mathrm{obs}}.
\]

Für eine reduzierte Darstellung reicht \(\mathcal T_N\to\mathcal T_{\mathrm{eff}}\) nicht aus. Für die Ablenkung wird zusätzlich die Konvergenz der Ableitungen benötigt:

\[
\frac{d\mathcal T_N}{db}\longrightarrow\frac{d\mathcal T_{\mathrm{eff}}}{db}.
\]

Das detaillierte Knotenmodell bleibt Referenz; eine Reduktion muss nachweisen, welche Observablen und Ableitungen sie erhält.

## 7. Arbeitsregister

| Paket | Status |
|---|---|
| Originale WST axiomatisch rekonstruieren | OFFEN |
| Relationale Zustände von räumlichen Gittern trennen | OFFEN |
| Traversal ohne vorausgesetzte physikalische Zeit definieren | OFFEN |
| Operationale Abbildung auf Eigenzeit | OFFEN |
| Kohärente Signalüberlagerung physikalisch begründen | OFFEN |
| Rutherford-Referenz | Teilweise als Lean-Modul vorhanden; neue Kette offen |
| Eikonalphase aus SSZ herleiten | OFFEN |
| Schwarzschild-Referenz bis vierter Ordnung unabhängig reproduzieren | OFFEN |
| Abel-Vorwärts- und Rücktransformation formal beweisen | OFFEN; numerische synthetische Kontrolle vorhanden |
| Segmentzonen rekonstruieren | Analytischer Entwurf, keine SSZ-Herleitung |
| Uhrenrate und optische Geometrie kombinieren | Formale Herleitung offen |
| Innere und äußere Segmentierung getrennt identifizieren | OFFEN |
| Dynamische Sagnac-Rotation integrieren | OFFEN |
| Photonensphäre und Segmentdeckel | OFFEN |
| Konvergenz mikro-/effektiver Observablen | OFFEN |
| Verblindete GR-/SSZ-Vergleichstests | OFFEN |
| Alternativmodelle für identische Daten konstruieren | OFFEN |
| Lean-Kernel- und Axiom-Audit des Gesamtprogramms | OFFEN |

## 8. Anti-Zirkularität und WST-Grenzen

Parameter dürfen nicht an denselben Daten bestimmt werden, mit denen anschließend ihre Vorhersagekraft belegt werden soll. Trainings- und Validierungsdaten sind zu trennen; alternative Modelle mit identischen Beobachtungen sind ausdrücklich zu konstruieren.

Die ursprüngliche WST wird nicht ungeprüft übernommen. Unterschiedliche Geschwindigkeiten implizieren keine unterschiedlichen Elektronenruhemassen. Eine rein elektromagnetische Materiewellen-Erklärung muss auch Neutronen-, Atom- und Molekülinterferenz, Born-Regel, Energie-/Impulserhaltung, Kausalität und Quantenkorrelationen reproduzieren. Diese Anforderungen bleiben offen.
