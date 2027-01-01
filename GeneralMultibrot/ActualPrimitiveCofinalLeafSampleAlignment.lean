/- A strictly increasing tail reduction turns the genuine
eventual uniform multiplier sample provider into the all-sequence
alignment premise of the actual moving bad-pick theorem. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingUniformLeafAlignmentStrict
public import GeneralMultibrot.ActualPrimitiveAlignedMultiplierBadPickSubseq
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveBanachSlice
namespace GeneralMultibrot.ActualPrimitiveCofinalLeafSampleAlignment
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem actual_cofinal_leaf_sample_alignment
    {d:ℕ}{X W:Set ℂ}{p q₀:Tan d X}{r:ℝ}
    {y:ℂ}(R:ℂ≃ₜℂ)(μ:Tan d X→ℂ)
    (Sample:Tan d X→Prop)
    (hSample:∀ᶠ q in 𝓝 p,μ q=μ p→Sample q)
    (hReady:∀q:ℕ→Tan d X,Tendsto q atTop (𝓝 p)→
      (∀n,q n∈ball q₀ r∧μ (q n)=μ p∧Sample (q n))→
      ∃s:ℕ→ℕ,StrictMono s∧∃l:Ultrafilter ℕ,l≤(atTop:Filter ℕ)∧
        ∃J:ℕ→ℂ≃ₜℂ,∃β:ℕ→BeltramiCoeff,
          (∀ᶠ n in l,IsQCAnalytic (J n) (β n)∧J n 0=0∧
            (∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (J n) z)∧
            ∀z,J n z∈W→fn (q (s n)) (J n z)=J n (criticalIter d y z))∧
          (∀z:ℂ,Tendsto (fun v:ℕ × ℂ=>J v.1 v.2) ((l:Filter ℕ)×ˢ𝓝 z) (𝓝 (R z)))∧
          (∀z:ℂ,Tendsto (fun v:ℕ × ℂ=>(J v.1).symm v.2) ((l:Filter ℕ)×ˢ𝓝 z) (𝓝 (R.symm z)))):
    ∀q:ℕ→Tan d X,Tendsto q atTop (𝓝 p)→
      (∀n,q n∈ball q₀ r∧μ (q n)=μ p)→
      ∃s:ℕ→ℕ,StrictMono s∧∃l:Ultrafilter ℕ,l≤(atTop:Filter ℕ)∧
        ∃J:ℕ→ℂ≃ₜℂ,∃β:ℕ→BeltramiCoeff,
          (∀ᶠ n in l,IsQCAnalytic (J n) (β n)∧J n 0=0∧
            (∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (J n) z)∧
            ∀z,J n z∈W→fn (q (s n)) (J n z)=J n (criticalIter d y z))∧
          (∀z:ℂ,Tendsto (fun v:ℕ × ℂ=>J v.1 v.2) ((l:Filter ℕ)×ˢ𝓝 z) (𝓝 (R z)))∧
          (∀z:ℂ,Tendsto (fun v:ℕ × ℂ=>(J v.1).symm v.2) ((l:Filter ℕ)×ˢ𝓝 z) (𝓝 (R.symm z))):=by
  intro q hq hEach
  have hEv:∀ᶠ n in atTop,Sample (q n):=(hq.eventually hSample).mono fun n hn=>hn ((hEach n).2)
  obtain ⟨N,hN⟩:=eventually_atTop.1 hEv
  let t(n:ℕ):ℕ:=n+N
  have ht:StrictMono t:=fun a b hab=>Nat.add_lt_add_right hab N
  obtain ⟨s,hs,l,hl,J,β,hJ,hF,hI⟩:=hReady (q∘t) (hq.comp ht.tendsto_atTop)
    (fun n=>⟨(hEach (t n)).1,(hEach (t n)).2,hN (t n) (Nat.le_add_left _ _)⟩)
  exact ⟨t∘s,ht.comp hs,l,hl,J,β,hJ,hF,hI⟩
end GeneralMultibrot.ActualPrimitiveCofinalLeafSampleAlignment
