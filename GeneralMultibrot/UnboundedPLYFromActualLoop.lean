/- Actual full degree-d external circle + marked physical loop + true
ordered dynamical rays ⇒ Pommerenke–Levin–Yoccoz estimate, with the
correct winding number and no assumed uniformization of the loop. -/
module
public import GeneralMultibrot.UnboundedPLYActualAnnulus
public import GeneralMultibrot.UnboundedPLYRayFan

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open scoped Real ENNReal
open GeneralMultibrot.UnboundedPLYExterior GeneralMultibrot.UnboundedPLYActualAnnulus
open GeneralMultibrot.UnboundedPLYLoopMetric GeneralMultibrot.UnboundedPLYRayFan
open GeneralMultibrot.UnboundedPLYBound GeneralMultibrot.UnboundedPLYHarnack
namespace GeneralMultibrot.UnboundedPLYFromActualLoop
set_option maxHeartbeats 1200000

/-- Actual polynomial-like return P with the literal degree count d,
literal compact full filled set K, and literal outside punctures E. A
short marked loop in C\(K∪E) controls the multiplier at any genuine
ordered repelling ray cycle, with actual rotation a/p. -/
theorem actual_PLY_from_marked_loop {d m p:ℕ} {a:ℤ} {P:Polynomial ℂ}
    {K D D' E:Set ℂ} (Y:Dyn d (fun w=>P.eval w) K D D')
    {φ Θ:ℂ→ℂ} (X:Ext K φ Θ) (hE:E.Finite) (hDis:Disjoint K E)
    (hcrit:∀ z,P.derivative.eval z=0→P.eval z∈K∪E)
    {L:ℝ} (hL:0<L) {γ:ℝ→ℂ} (hγ:PwSmooth γ)
    (hMark:MarkedLoop (K∪E)ᶜ φ γ) (hLen:len (K∪E)ᶜ γ≤ENNReal.ofReal L)
    {z lam:ℂ} {e:ℝ} {R S:ℤ→ℝ→ℂ}
    (fan:RayFan ((fun w=>P.eval w)^[m]) z lam p a e R S)
    (hzK:z∈K) (hout:∀ s,R 0 s∉K) :
    ‖lam-exp (2*π*I*(a/p))‖≤Real.exp
      (2*(Real.log d+4*π*(1+d))*m*(1+2*π*L)/p)-1 := by
  obtain ⟨A,B,ρ,c,d',C,hs⟩ := exists_circ Y X
  have he := C.degree_eq X Y hs
  subst d'
  obtain ⟨V,V',hVo,hKV,Q⟩ := return_of_circ Y X C hs hcrit
  obtain ⟨q,g,N⟩ := actual_annulus_from_marked_loop Y.isCompact_K Y.nontriv X hE hDis hVo hKV hL hγ hMark hLen
  let L' := 2*π*L
  have hL' : 0<L' := by positivity
  have hWidth:2*π^2/L'=π/L:=by unfold L';field_simp
  have N' : Annulus K E V Θ q g (2*π^2/L') := hWidth.symm ▸ N
  have RD := rayData Y X C hs fan hzK hout
  have ⟨y,hy,hyF,hyLim,D,hD,hD1,hν,hPly⟩ := RD.prop_3_7 (fan.raysCcw RD)
  have hb : ∀ w:ℂ,‖w‖=1→Real.log ‖deriv A w‖≤(Real.log d+4*π*(1+d))*(1+L') :=
    fun w hw=>(lemma_3_4_of_annulus_degree Q hL' N' hw).2
  exact hPly (Real.log d+4*π*(1+d)) L' hb

end GeneralMultibrot.UnboundedPLYFromActualLoop
