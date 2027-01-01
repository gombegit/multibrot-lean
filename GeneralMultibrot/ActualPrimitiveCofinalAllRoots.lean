/- Upgrade a pointwise/cofinal actual diagonal comparison to a
uniform statement on the ENTIRE nearby compact physical disc.
Bad roots are selected from the SAME moved family; every selected
sequence accumulates at the sole original root. Contradiction
with the genuine cofinal comparison suffices. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
namespace GeneralMultibrot.ActualPrimitiveCofinalAllRoots
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_cofinal_all_eligible_roots
    {Y:Type*}[TopologicalSpace Y][T2Space Y]
    {G:Set (Y × ℂ)}(hG:IsClosed G)
    {y:Y}{z:ℂ}(A:FixedResidual G y z){s:ℝ}(hs:s≤A.r)
    {u:ℕ→Y}(hu:Tendsto u atTop (𝓝 y))
    {P:ℕ→ℂ→Prop}
    (hCompare:∀φ:ℕ→ℕ,StrictMono φ→∀w:ℕ→ℂ,Tendsto w atTop (𝓝 z)→
      (∀j,w j∈closedBall z s∧w j∈Fiber G (u (φ j)))→
      ∃ψ:ℕ→ℕ,StrictMono ψ∧∀ᶠ j in atTop,P (φ (ψ j)) (w (ψ j))):
    ∀ᶠ j in atTop,∀w∈closedBall z s,w∈Fiber G (u j)→P j w:=by
  by_contra hn
  have hbad:∃ᶠ j in atTop,∃w∈closedBall z s,w∈Fiber G (u j)∧¬P j w:=by
    apply (not_eventually.1 hn).mono
    intro j hj
    push_neg at hj
    exact hj
  obtain ⟨φ,hφ,hf⟩:=extraction_of_frequently_atTop hbad
  -- use a literal strictly increasing sequence of bad indices
  choose w hw hW hBad using hf
  obtain ⟨v,hv,θ,hθ,hθLim⟩:=(isCompact_closedBall z s).tendsto_subseq hw
  have hPair:Tendsto (fun n=>(u (φ (θ n)),w (θ n))) atTop (𝓝 (y,v)):=
    ((hu.comp hφ.tendsto_atTop).comp hθ.tendsto_atTop).prodMk_nhds hθLim
  have hvG:(y,v)∈G:=hG.mem_of_tendsto hPair (Eventually.of_forall (fun n=>hW (θ n)))
  have hvz:v=z:=A.sole v (closedBall_subset_closedBall hs hv)
    ((A.valid v (closedBall_subset_closedBall hs hv)).2 hvG)
  have hθz:Tendsto (fun n=>w (θ n)) atTop (𝓝 z):=hvz ▸ hθLim
  obtain ⟨ψ,hψ,hGood⟩:=hCompare (φ∘θ) (hφ.comp hθ) (w∘θ) hθz
    (fun n=>⟨hw (θ n),hW (θ n)⟩)
  obtain ⟨n,hn⟩:=hGood.exists
  exact hBad (θ (ψ n)) hn

/-- Scalar roots of the same uniformly convergent moved family also
accumulate at the sole original root, even before eligibility.
Useful for the lower (scalar-zero gives eligible) direction. -/
theorem actual_cofinal_all_scalar_roots
    {z:ℂ}{s:ℝ}{f:ℂ→ℂ}{F:ℕ→ℂ→ℂ}
    (hCont:ContinuousOn f (closedBall z s))(hOnly:∀w∈closedBall z s,f w=0→w=z)
    (hConv:TendstoUniformlyOn F f atTop (closedBall z s))
    {P:ℕ→ℂ→Prop}
    (hCompare:∀φ:ℕ→ℕ,StrictMono φ→∀w:ℕ→ℂ,Tendsto w atTop (𝓝 z)→
      (∀j,w j∈closedBall z s∧F (φ j) (w j)=0)→
      ∃ψ:ℕ→ℕ,StrictMono ψ∧∀ᶠ j in atTop,P (φ (ψ j)) (w (ψ j))):
    ∀ᶠ j in atTop,∀w∈closedBall z s,F j w=0→P j w:=by
  by_contra hn
  have hbad:∃ᶠ j in atTop,∃w∈closedBall z s,F j w=0∧¬P j w:=by
    apply (not_eventually.1 hn).mono
    intro j hj
    push_neg at hj
    exact hj
  obtain ⟨φ,hφ,hf⟩:=extraction_of_frequently_atTop hbad
  choose w hw hW hBad using hf
  obtain ⟨v,hv,θ,hθ,hθLim⟩:=(isCompact_closedBall z s).tendsto_subseq hw
  have hUni:=hConv.seq_tendstoUniformlyOn (φ∘θ) (hφ.comp hθ).tendsto_atTop
  have hWith:Tendsto (fun n=>w (θ n)) atTop (𝓝[closedBall z s] v):=
    tendsto_nhdsWithin_iff.2 ⟨hθLim,Eventually.of_forall (fun n=>hw (θ n))⟩
  have hLim:Tendsto (fun n=>F (φ (θ n)) (w (θ n))) atTop (𝓝 (f v)):=
    hUni.tendsto_comp (hCont v hv) hWith
  have hv0:f v=0:=tendsto_nhds_unique hLim (by
    simpa[hW] using (tendsto_const_nhds:Tendsto (fun _:ℕ=>(0:ℂ)) atTop (𝓝 0)))
  have hvz:v=z:=hOnly v hv hv0
  have hθz:Tendsto (fun n=>w (θ n)) atTop (𝓝 z):=hvz ▸ hθLim
  obtain ⟨ψ,hψ,hGood⟩:=hCompare (φ∘θ) (hφ.comp hθ) (w∘θ) hθz
    (fun n=>⟨hw (θ n),hW (θ n)⟩)
  obtain ⟨n,hn⟩:=hGood.exists
  exact hBad (θ (ψ n)) hn
end GeneralMultibrot.ActualPrimitiveCofinalAllRoots
