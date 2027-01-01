/-
The closed low-height left-sector core lies inside its actual raw
target, including both shared boundary rays. This is the compact part
of the final marked source capture; the other pieces are separately
selected finite tubes and disks.
-/
module
public import GeneralMultibrot.ActualRawTargetCap
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation
namespace GeneralMultibrot.ActualFinalCoreCapture
set_option maxHeartbeats 1000000

theorem actual_closed_core_capture {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {A B H s ε ρ h : ℝ} {q : ℂ}
    (hs : 0<s) (hε : 0<ε) (hρ : 0<ρ) (hh : h<H)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q))
    (hLowA : ∀ v∈Ioc 0 s,physicalStrip hd c (v,A)∈ball q ρ)
    (hLowB : ∀ v∈Ioc 0 s,physicalStrip hd c (v,B)∈ball q ρ) :
    let U := connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2))
    let C := closure U ∩ {z : ℂ | greenPotential d c z≤h}
    IsCompact C ∧ C⊆rawRegion hd c A B H s ε ρ q := by
  dsimp only
  let G := actualClosedRay hd c A q ∪ actualClosedRay hd c B q
  let U := connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  let C := closure U ∩ {z : ℂ | greenPotential d c z≤h}
  have hG := actual_closed_pair_line hd hc hlandA hlandB
  have hGc : Continuous (fun z : ℂ=>greenPotential d c z) :=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hCcl : IsClosed C := isClosed_closure.inter (isClosed_le hGc continuous_const)
  have hCb : Bornology.IsBounded C :=
    (ExteriorCovering.isCompact_greenSet hd c (I:=Icc 0 h) isCompact_Icc).isBounded.subset
      (fun z hz=>⟨greenPotential_nonneg d hd c z,hz.2⟩)
  refine ⟨isCompact_of_isClosed_isBounded hCcl hCb,?_⟩
  intro z hz
  have hzH : greenPotential d c z<H := lt_of_le_of_lt hz.2 hh
  rcases CutTopology.closure_comp hG.1 _ hz.1 with hzU|hzG
  · exact Or.inl (Or.inl (Or.inl ⟨hzU,hzH⟩))
  · have hboundary (a : ℝ)
        (hl : Tendsto (fun v=>physicalStrip hd c (v,a)) (𝓝[>] 0) (𝓝 q))
        (hLow : ∀ v∈Ioc 0 s,physicalStrip hd c (v,a)∈ball q ρ)
        (hw : z∈actualClosedRay hd c a q) :
        z∈openTube hd c a s H ε ∪ ball q ρ := by
      obtain ⟨v,hv,rfl⟩ := hw
      have hvg : v<H := by
        change greenPotential d c (completedRay hd c a q v)<H at hzH
        rw [completedRay_green hd hc hl v hv] at hzH
        exact hzH
      rcases hv.eq_or_lt with h0|hvpos
      · subst v
        right; simpa [completedRay,extendLanding] using (show q∈ball q ρ from mem_ball_self hρ)
      · rw [completedRay,extendLanding,ite_eq_left hvpos]
        by_cases hvs : v≤s
        · exact Or.inr (hLow v ⟨hvpos,hvs⟩)
        · exact Or.inl ⟨(v,a),⟨⟨lt_of_not_ge hvs,hvg⟩,⟨by linarith,by linarith⟩⟩,rfl⟩
    rcases hzG with hA|hB
    · rcases hboundary A hlandA hLowA hA with h|h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
    · rcases hboundary B hlandB hLowB hB with h|h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

end GeneralMultibrot.ActualFinalCoreCapture
