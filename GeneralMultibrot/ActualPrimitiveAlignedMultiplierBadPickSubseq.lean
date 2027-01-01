/- The exact selection bridge from genuine same-multiplier aligned
ultrafilter sample charts (uniform physical cap already established)
to the bad-pick premise in MovingLeafCofinalFixedness. No fixedness
assumed. One bad point remains bad after any cofinal extraction.
SOURCE ONLY. -/
module
public import GeneralMultibrot.CompactFilter
public import GeneralMultibrot.ActualPrimitiveMovingLeafCofinalFixedness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
namespace GeneralMultibrot.ActualPrimitiveAlignedMultiplierBadPickSubseq
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_aligned_multiplier_bad_pick_subseq
    {d:ℕ}{y:ℂ}{H:ℂ≃ₜℂ}{X:Set ℂ}{q₀:Tan d X}
    {a' a h b c E:ℝ}{χ:ℂ→ℝ}
    (P:Projection d y H X q₀ a' a h b c E χ)
    {label:ℂ}{R:ℂ≃ₜℂ}
    {p:Tan d X}{r:ℝ}(hp:p∈ball q₀ r)
    (g:Tan d X→Tan d (cap d y H E))(μ:Tan d X→ℂ)
    (hAlign:∀q:ℕ→Tan d X,Tendsto q atTop (𝓝 p)→
      (∀n,q n∈ball q₀ r∧μ (q n)=μ p)→
      ∃s:ℕ→ℕ,StrictMono s∧∃l:Ultrafilter ℕ,l≤(atTop:Filter ℕ)∧
        ∃J:ℕ→ℂ≃ₜℂ,∃β:ℕ→BeltramiCoeff,
          (∀ᶠ n in l,IsQCAnalytic (J n) (β n)∧J n 0=0∧
            (∀ᵐ z:ℂ,z∈filledJuliaSet d label→DifferentiableAt ℂ (J n) z)∧
            ∀z,J n z∈cap d y H E→fn (q (s n)) (J n z)=J n (criticalIter d label z))∧
          (∀z:ℂ,Tendsto (fun v:ℕ × ℂ=>J v.1 v.2) ((l:Filter ℕ)×ˢ𝓝 z) (𝓝 (R z)))∧
          (∀z:ℂ,Tendsto (fun v:ℕ × ℂ=>(J v.1).symm v.2) ((l:Filter ℕ)×ˢ𝓝 z) (𝓝 (R.symm z)))):
    (¬∀ᶠ q in 𝓝 p,μ q=μ p→ g q=tanRestrict P.sub q)→
      ∀δ>0,∀B>0,∃q:Tan d X,q∈ball q₀ r∧dist q p<δ∧μ q=μ p∧
        g q≠tanRestrict P.sub q∧∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,
        IsQCAnalytic J β∧J 0=0∧
        (∀ᵐ z:ℂ,z∈filledJuliaSet d label→DifferentiableAt ℂ J z)∧
        (∀z,J z∈cap d y H E→fn q (J z)=J (criticalIter d label z))∧
        (∀z∈closedBall (0:ℂ) B,dist (J z) (R z)<δ)∧
        (∀z∈closedBall (0:ℂ) B,dist (J.symm z) (R.symm z)<δ):=by
  intro hBad δ hδ B hB
  have hFreq:∃ᶠ q in 𝓝 p,μ q=μ p∧g q≠tanRestrict P.sub q:=
    (not_eventually.1 hBad).mono fun q h=>not_imp.1 h
  have hBall:∀ᶠ q in 𝓝 p,q∈ball q₀ r:=isOpen_ball.mem_nhds hp
  obtain ⟨q,hq,hBadq⟩:=exists_seq_forall_of_frequently (hFreq.and_eventually hBall)
  obtain ⟨s,hs,l,hl,J,β,hJ,hForward,hInverse⟩:=hAlign q hq (fun n=>⟨(hBadq n).2,(hBadq n).1.1⟩)
  have hNear:∀ᶠ n in l,dist (q (s n)) p<δ:=hl ((hq.comp hs.tendsto_atTop).eventually_mem (ball_mem_nhds _ hδ))
  let C:=closedBall (0:ℂ) B
  have hC:IsCompact C:=isCompact_closedBall _ _
  have hUnif:∀ᶠ n in l,∀z∈C,dist (J n z) (R z)<δ:=by
    apply GeneralMultibrot.eventually_forall_on_compact hC
    intro z hz
    have hT:Tendsto (fun v:ℕ × ℂ=>dist (J v.1 v.2) (R v.2)) ((l:Filter ℕ)×ˢ𝓝 z) (𝓝 0):=by
      simpa using (hForward z).dist (R.continuous.continuousAt.tendsto.comp tendsto_snd)
    exact hT.eventually_mem (Iio_mem_nhds hδ)
  have hUnifI:∀ᶠ n in l,∀z∈C,dist ((J n).symm z) (R.symm z)<δ:=by
    apply GeneralMultibrot.eventually_forall_on_compact hC
    intro z hz
    have hT:Tendsto (fun v:ℕ × ℂ=>dist ((J v.1).symm v.2) (R.symm v.2)) ((l:Filter ℕ)×ˢ𝓝 z) (𝓝 0):=by
      simpa using (hInverse z).dist (R.symm.continuous.continuousAt.tendsto.comp tendsto_snd)
    exact hT.eventually_mem (Iio_mem_nhds hδ)
  obtain ⟨n,hn⟩:=(hJ.and (hNear.and (hUnif.and hUnifI))).exists
  exact ⟨q (s n),(hBadq (s n)).2,hn.2.1,(hBadq (s n)).1.1,(hBadq (s n)).1.2,
    J n,β n,hn.1.1,hn.1.2.1,hn.1.2.2.1,hn.1.2.2.2,hn.2.2.1,hn.2.2.2⟩
end GeneralMultibrot.ActualPrimitiveAlignedMultiplierBadPickSubseq
