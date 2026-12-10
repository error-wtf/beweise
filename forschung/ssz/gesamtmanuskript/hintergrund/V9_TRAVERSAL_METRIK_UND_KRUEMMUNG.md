# V9 – Traversal-Hauptsymbol, metrische Rekonstruktion und Krümmung

9. Dezember 2026. **Analytisches Dossier; Lean-Quellen nicht kernelverifiziert.**
Fortsetzung von V8 und des gerichteten Referenzmodells (Manuskript Kap. 9).
Keine Änderung der acht analytischen Hauptziele. Keine Behauptung einer
fundamentalen SSZ-Feldgleichung oder empirischen Bestätigung.

## 1. Was von der Mikrostruktur tatsächlich folgt

Vier Einheitsrichtungen n_j mit Summe 0 und Summe n_j n_j^T=4I/3
liefern die isotrope Kovarianz C=I/3. Für positive Gewichte w_j,
Summe 1, seien b=Σw_j n_j und C=Σw_j(n_j-b)(n_j-b)^T.
Dann ist C positiv definit: a^TCa=0 würde a·n_j konstant für alle j
machen; die vier Ecken sind affin unabhängig, also a=0.
V8 mittelt gemeinsam rotierte Tetraeder; es erhält lokale Korrelationen.
Das ist räumliche Momenten-Isotropie, nicht schon eine Raumzeitdynamik.

Wähle wie im bisherigen gerichteten Referenzmodell eine reelle Matrix F
mit FF^T=3s² C, s>0, z.B. die positive Quadratwurzel. s ist ein
dimensionsloser Traversal-Skalenfaktor, nicht durch C bestimmt.
b bezeichnet im folgenden Hauptsymbol einen dimensionslosen Drift;
die Identifikation mit dem gewichteten Mittel ist eine Modellwahl.
Bei gleichen Gewichten gilt FF^T=s²I, b=0.

## 2. Expliziter unitärer Referenzschritt und Hauptsymbol

Wir benutzen x^0=ct, räumliche Koordinaten x^i. Frequenz Ω=ω/c
hat die gleiche Dimension wie der Wellenvektor k. Sei α_a hermitesch
mit α_a α_b+α_b α_a=2δ_ab I. Für zwei Komponenten sind die Pauli-
Matrizen ein Beispiel; für einen massiven Dirac-Referenzschritt
verwende α_a=diag(σ_a,-σ_a) und β=[[0,I],[I,0]].
Der Hauptteil ist

    H(k)=b·k I + Σ_a α_a (F^T k)_a.

Die vier gerichteten unitären Faktoren aus dem Manuskript sind
U_j=exp[-i (k·d_j)(n_j·α)], d_j=3cτ F n_j/4.
Multiplikation mit exp[-icτ b·k] und ggf. exp[-iτ mc²A β/ħ]
liefert eine unitäre Fourier-Evolution. Bei kleinen τ, festem k:

    U=I-i cτ [b·k I+α·F^T k+mcA β/ħ]+O(τ²).

Denn Σ (k·d_j)n_j= cτ F^T k. Die Massenterme sind nullter
Differentialordnung und ändern das Hauptsymbol nicht.
Diese Konstruktion setzt die Clifford-Operatoren, das Produktgesetz,
die Skalen F und die Driftwahl voraus. Für ortsabhängige Koeffizienten
ist dies eine eingefrorene lokale Hauptsymbolrechnung, kein Beweis
eines global unitären diskreten Gitters. Ein symmetrischer
Kontinuumsoperator in flachem dx-Maß kann durch
-i/2 Σ_i (V^i ∂_i+∂_i∘V^i) mit V^i=b^i I+Σα_a F^i_a
definiert werden. Die Ableitung der Koeffizienten ist nullter Ordnung;
globale Selbstadjungiertheit und Spinverbindung benötigen weitere Arbeit.

Aus der Clifford-Relation folgt exakt

    (H-b·k I)² = k^T FF^T k I.

Für die Pauli-Realisierung ist det(Ω I-H)=(Ω-b·k)²-k^T FF^T k;
für die genannte vierkomponentige Realisierung ist es dessen Quadrat.
Damit lautet die Charakteristik

    -(Ω-b·k)² + k^T FF^T k = 0.

Hier ist der Kovektor ξ=(-Ω,k), sodass die konforme inverse Metrik
als quadratische Form auf ξ geschrieben wird. Die Lorentz-Signatur
folgt aus der invertierbaren linearen Abbildung
(ξ0,k) -> (ξ0+b·k,F^T k) und Sylvesters Trägheitssatz.
Sie ist eine Folgerung des angenommenen hyperbolischen Symbols,
nicht der Rotationsisotropie allein.

## 3. Metrische Rekonstruktion und konforme Freiheit

Schreibe M=FF^T>0. Die inverse konforme Metrik und ihr Inverses sind

    h^{μν} = [[-1,-b^T],[-b,M-b b^T]],
    h_{μν} = [[-1+b^T M^-1 b,-b^T M^-1],
              [-M^-1 b,M^-1]].

Für einen unabhängigen positiven Lapse A:

    g=A²h,
    ds²=A²[-(dx0)²+(dx-b dx0)^T M^-1(dx-b dx0)].

det(g)=-A^8/det(M)<0. Der mitbewegte Beobachter dx/dx0=b
misst dτ/dt=A. Ein ortsfester Beobachter misst hingegen
A sqrt(1-b^T M^-1 b), sofern die Weltlinie zeitartig ist.
Diese Unterscheidung ist notwendig; bei großer Drift kann eine
ortsfeste Weltlinie sogar raumartig sein.

Der Lichtkegel fixiert die konforme Klasse: Bringe den Kegel durch
eine lineare Transformation in -t²+|x|²=0. Verschwindet eine
symmetrische quadratische Form q auf allen (1,n), |n|=1,
folgt durch n→-n, dass q_0i=0. Test mit n=e_i liefert
q_ii=-q_00, Test mit (e_i+e_j)/sqrt(2) liefert q_ij=0.
Also ist q proportional zur Minkowski-Form. Bei gemeinsamer
Lorentz-Signatur (-,+,+,+) und gleicher Zeitkonvention ist der Faktor
positiv. Für ein nichtentartetes Symbol + die unabhängige mitbewegte
Uhrenmessung A ist g daher eindeutig bestimmt (in den gewählten
Koordinaten), nicht allein aus Winkelmomenten.

Für b=0, M=s²I:

    B=A²/s²,   ds²=-A²c²dt²+B δ_ij dx^i dx^j,
    v_coord,null=cs,   v_lok=(sqrt(B)/A)v=v/s,
    dτ/dt=A sqrt(1-v_lok²/c²).

Falls A=(1+Xi_out)^-1 und 1+Xi_in=γ_lok identifiziert werden,
folgt D=A/γ_lok. Xi_in ist eine Weltliniengröße, kein
Metrikkoeffizient. Die relationale Rekonstruktion B=A²/s² ist
exakt; s(x) selbst muss unabhängig gemessen oder dynamisch
hergeleitet werden. Eine Uhrenrate allein legt B nicht fest.

## 4. Krümmung für zwei unabhängige statische Felder

Sei a=log A, b_s=1/2 log B; b_s ist NICHT der Driftvektor.
Setze h_ij=B δ_ij und x0=ct. Konvention:
R^ρ_{σμν}=∂_μΓ^ρ_{νσ}-∂_νΓ^ρ_{μσ}
+Γ^ρ_{μλ}Γ^λ_{νσ}-Γ^ρ_{νλ}Γ^λ_{μσ}.
Alle Ableitungen im Folgenden sind euklidische Ortsableitungen.
Für C²-Felder:

    Γ^0_{0i}=a_i, Γ^i_{00}=A²/B a_i,
    Γ^i_{jk}=δ^i_j b_{s,k}+δ^i_k b_{s,j}-δ_jk b_{s,i}.

Alle übrigen Christoffelsymbole bis auf untere Symmetrie sind null.
Durch Einsetzen in die Definition:

    R_{0i0j}=A Hess_h(A)_ij
      =A²[a_ij+a_i a_j-a_i b_{s,j}-a_j b_{s,i}
             +δ_ij ∇a·∇b_s],
    R_{0ijk}=0,
    P_ij=-b_{s,ij}+b_{s,i}b_{s,j}-δ_ij|∇b_s|²/2,
    R_{ijkl}=B(δ_ik P_jl+δ_jl P_ik-δ_il P_jk-δ_jk P_il).

Der letzte Ausdruck ist der räumliche Riemann-Tensor der konform
flachen 3-Metrik. Seine Kontraktion ergibt
Ric(h)_ij=-b_{s,ij}+b_{s,i}b_{s,j}
           -δ_ij(Δb_s+|∇b_s|²).
Die weiteren Kontraktionen sind

    Ric_00=A²/B (Δa+|∇a|²+∇a·∇b_s),
    Ric_ij=Ric(h)_ij - [a_ij+a_i a_j-a_i b_{s,j}
                        -a_j b_{s,i}+δ_ij∇a·∇b_s],
    Scal=B^-1[-4Δb_s-2|∇b_s|²
              -2Δa-2|∇a|²-2∇a·∇b_s],
    Einstein_00=A²/B[-2Δb_s-|∇b_s|²].

Die räumliche Einstein-Komponente ist Ric_ij - h_ij Scal/2.
Dies sind geometrische Identitäten, nicht postulierte Feldgleichungen.
Für B=1 und A=1/(1+Xi) reduziert sich der erste Ausdruck zu
2 Xi_i Xi_j/(1+Xi)^4 - Xi_ij/(1+Xi)^3, exakt wie in der
Diskussion. Eine affine positive A bei B=1 ergibt überall
verschwindende Krümmung (lokales Rindler-Beispiel); konstantes
A und B ergeben ebenfalls flache Raumzeit.

## 5. Anschluss an das quartische SSZ-Vergleichsmodell

Der bisherige exponentielle Kandidat benutzt y=-log(1+Xi_out),
A=e^y und B=e^-2y. Die dortige Materiegleichung besitzt
den eingefrorenen Hauptteil e^-4y ∂_0²-Δ (x0=ct).
Somit s=e^{2y}; unsere Rekonstruktion liefert exakt B=A²/s²=e^-2y.
Dies ist eine Konsistenzprüfung der bereits gewählten Materiedynamik,
keine unabhängige Ableitung aus V8.

Mit a=y, b_s=-y ergibt sich

    Ric_00=e^{4y} Δy,
    Ric_ij=δ_ij Δy-2 y_i y_j,
    Scal=2e^{2y}(Δy-|∇y|²),
    Einstein_00=e^{4y}(2Δy-|∇y|²).

Für y=-μ/r im Außenraum r>0 gilt Δy=0 und
|∇y|²=μ²/r⁴. Damit

    Scal=-2 e^{-2μ/r} μ²/r⁴,
    Ric_ij=-2 μ² x_i x_j/r^6.

Für μ≠0 ist dies NICHT Ricci-flaches Einstein-Vakuum. Der
exponentielle Kandidat stimmt zwar in bestimmten schwachen
Ordnungen mit GR überein, aber die nichtverschwindende Ricci-
Krümmung ist ein konkreter Konsistenztest. Falls man
Einstein-Gleichungen fordert, wäre ein effektiver Stress-Tensor
erforderlich; hier wird keine physikalische Quelle dafür behauptet.
Bei B=1 fordert Ric=0 genau Hess(A)=0, also A affin auf
zusammenhängenden offenen euklidischen Gebieten. Unter globaler
asymptotischer Flachheit mit A→1 außerhalb einer Kugel bleibt
nur A=1 im zusammenhängenden Außenraum. Nichttriviales
statisches Einstein-Vakuum benötigt somit räumliche Geometrie.

## 6. Warum isotrope Orientierung allein nicht genügt

Ein klassischer unabhängiger räumlicher Schritt ε n_j bei
gleicher Wahrscheinlichkeit hat E[Δx]=0 und Kovarianz ε² I/3.
Taylorentwicklung des Übergangsoperators liefert
P f=f+ε² Δf/6+O(ε³). Im Skalierungslimit ε²/Δt→6D
entsteht die Wärmegleichung ∂t f=DΔf. Ihr Fourierfaktor
exp(-D|k|²t) ist dissipativ und ihr Kern für t>0 überall
positiv: kein endlicher Lichtkegel. V8-Rotationsdiffusion betrifft
Orientierungen, nicht automatisch räumliche Diffusion.
Gleiches zweites Moment kann daher mit parabolischer oder
hyperbolischer Dynamik verträglich sein. Ein Träger der
reversiblen bzw. unitären Traversaldynamik muss unabhängig
begründet werden. Auch der endliche diskrete Frontkegel des
V1-Referenzwalks (√3 c bei F=I entlang einer Achse) darf nicht
mit dem Niederfrequenz-Hauptsymbolkegel identifiziert werden.

## 7. Offene Anschlussfragen / Prüfmatrix

- GEO-09-01: tatsächliche konforme Hauptsymbolrekonstruktion
  für die angegebene Clifford-Klasse: analytisch ausgearbeitet.
- GEO-09-02: Uhrenkalibrierung, Shift, lokale Geschwindigkeit:
  algebraische Identitäten, mit unabhängiger Uhrenmessung.
- GEO-09-03: allgemeiner statischer Riemann-/Ricci-Tensor:
  analytische Herleitung; unabhängige Komponentenrechnungen
  im Skript. In Lean nur algebraische Jet-Brücken.
- GEO-09-04: No-Go für exponentielles GR-Vakuum und B=1:
  analytische Folgerung, kein No-Go für alle SSZ-Modelle.
- DYN-09-01: mikroskopische Auswahl der Clifford-Dynamik und
  der Skalen A,F,b; offene fundamentale Verpflichtung.
- DYN-09-02: zeitabhängiges Tetradenfeld, Spinverbindung,
  lokale Boost-Symmetrie und gemeinsamer Kegel aller Felder:
  offen. Insbesondere das V4-Problem der Charakteristiken
  des naiven dynamischen quartischen Terms bleibt bestehen.
- DYN-09-03: Variationsprinzip für g und tensorielle
  gravitative Feldgleichungen, Quellkopplung, Bianchi-Konsistenz,
  Erhaltung und experimentelle Tests: offen.
- LEAN-09-01: vollständige Formalisierung von Clifford-Matrix,
  Signatur, Differentialgeometrie und Kontinuumslimit: offen.
  Keine Änderung der acht Hauptverpflichtungen und FinitePlateauTarget.

## Mathematische Referenz zur Einordnung

Die Hauptsymbol- und statischen Krümmungskonstruktionen verwenden
bekannte Clifford- und Differentialgeometrie, nicht als neu
beanspruchte allgemeine Sätze. Sie werden hier auf SSZ-Referenzmodelle
angewandt. Hintergrund: Dobarro & Ünal, *Special standard static
space-times*, (Verlagsseite: https://www.sciencedirect.com/science/article/abs/pii/S0362546X0400286X);
*Reduction of the n-dimensional static vacuum Einstein equation and
generalized Schwarzschild solutions*, https://doi.org/10.1016/j.jmaa.2018.09.042.
Die Gleichungen oben sind direkt aus dem angegebenen Ansatz
hergeleitet; kein vollständiger externer Literaturreview.
