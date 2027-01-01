/- An actual center-style finite net produces the genuine positively
marked short-loop class needed by PLY, after removing the larger cap and
all omitted closed neighborhoods. No loop is postulated. -/
module
public import GeneralMultibrot.UnboundedPLYNetLoop

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedPLYNetLoop
open GeneralMultibrot.UnboundedPLYLoopMetric
open GeneralMultibrot.UnboundedPLYEnclosingLoop
open GeneralMultibrot.UnboundedPLYExterior
open GeneralMultibrot.UnboundedPLYActualAnnulus
namespace GeneralMultibrot.UnboundedPLYMarkedNet

/-- True quantitative monotonicity of hyperbolic length under enlarging
the open domain. -/
lemma len_mono_domain {Y Y':Set ℂ} (hY:IsOpen Y) (hsub:Y⊆Y')
    {γ:ℝ → ℂ} (hγ:MapsTo γ (Icc 0 1) Y):len Y' γ≤len Y γ:=by
  unfold len
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right (lam_anti hY hsub (hγ ht)) (norm_nonneg _)

/-- The full cut-domain estimate of the net construction yields an
actual peripheral loop around K in the physical punctured plane. -/
theorem marked_loop_of_actual_net {K E E₀:Set ℂ} {φ Θ:ℂ → ℂ} (X:Ext K φ Θ)
    (hKn:K.Nonempty) (hE:E.Finite) (hE':E.Nontrivial) {P:ℂ → ℂ} (hP:Univ Eᶜ P)
    {g:ℂ → ℂ} {M:ℕ} (hM:0<M) (hg:ContinuousOn g (closedBall 0 1))
    (hgY:∀ b∈Sh M,g b∈Eᶜ) {ρ:ℝ} (hρ:0≤ρ)
    {N:Finset ℂ} (hN:(N:Set ℂ)⊆Sh M)
    (hnet:∀ b∈Sh M,∃ b'∈N,Near P 1 (g b) (g b'))
    {Pl:Set ℂ} (hPo:IsOpen Pl) (hPb:Bornology.IsBounded Pl) (hPc:IsConnected Pl)
    (hK:K⊆closure Pl) (hΓ:∀ z∈frontier Pl,∃ b∈Sh M,Near P ρ z (g b))
    {ι:Type*} {w:ι → ℂ} {Δ:ι → Set ℂ} (hwE:∀ i,w i∈E)
    (hgw:∀ i,∀ b:ℂ,‖b‖≤1 → g b≠w i)
    (hΔ:∀ i,IsPreconnected (Δ i)) (hΔw:∀ i,w i∈Δ i)
    (hΔclosed:IsClosed (⋃ i,Δ i)) (hE₀:E₀⊆⋃ i,Δ i)
    (hsep:∀ i,∀ z∈Δ i,∀ b∈Sh M,¬Near P (ρ+5) z (g b))
    (hnw:∀ i,∀ Φ ℓ:ℂ → ℂ,ContinuousOn Φ (ball 0 1) → 
      (∀ z:ℂ,‖z‖<1 → exp (Φ z)=P z-w i) → ContinuousOn ℓ (closedBall 0 1) → 
      (∀ b:ℂ,‖b‖≤1 → exp (ℓ b)=g b-w i) → 
      ∀ u v b b':ℂ,‖u‖<1 → ‖v‖<1 → b∈Sh M → b'∈Sh M → P u=g b → P v=g b' → 
        dd u v≤2*ρ+7 → Φ v-Φ u=ℓ b'-ℓ b) :
    ∃ γ:ℝ → ℂ,PwSmooth γ ∧ MarkedLoop (K∪E₀)ᶜ φ γ ∧
      len (K∪E₀)ᶜ γ≤4*ENNReal.ofReal (N.card*(2*π*Real.sinh (ρ+3))) := by
  obtain ⟨J,hJs,hcl,hinj,havoid,hinside,houtside,hlen⟩:=
    loop_of_net hE hE' hP hM hg hgY hρ hN hnet hPo hPb hPc hΓ hwE hgw hΔ hΔw hsep hnw
  have hsub:(closure Pl∪⋃i,Δ i)ᶜ⊆(K∪E₀)ᶜ:=compl_subset_compl.mpr (union_subset_union hK hE₀)
  have hJ:Enclosing K E₀ J:=⟨hJs.1,hcl,hinj,fun t ht=>hsub (havoid t ht),
    fun z hz=>hinside z (hK hz),fun z hz=>by obtain ⟨i,hi⟩:=mem_iUnion.mp (hE₀ hz);exact houtside i z hi⟩
  obtain ⟨γ,hγ,hm,he⟩:=enclosing_has_marked X hKn hJ hJs.toLoopMetric
  refine ⟨γ,hγ,hm,?_⟩
  rw [he]
  exact (len_mono_domain (isClosed_closure.union hΔclosed).isOpen_compl hsub havoid).trans hlen

end GeneralMultibrot.UnboundedPLYMarkedNet
