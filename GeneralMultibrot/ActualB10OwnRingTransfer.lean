/- Exact transfer of low collar membership between the normalized
filled bush's OWN disk and its physical low funnel. It retains
the selected original P and its true half-strip fibers. -/
module
public import GeneralMultibrot.ActualB10PathPushBundle
public import GeneralMultibrot.ActualB10PhysicalOwnRing
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal
namespace GeneralMultibrot.ActualB10BoundedPathClass
set_option maxHeartbeats 2400000

theorem actual_own_ring_projection_transfer {Y K:Set ℂ}(A:FilledEnd Y K)
    {b:ℂ}(D:DiskCoordinates A.D b)
    (R:RingCoordinates (ball (0:ℂ) 1) (D.ψ '' A.C))(hR:R.h=A.h)
    (hRing:∀z∈S R.h,A.Q (D.φ (R.P z))=A.P z)
    (hCap:(A.Q∘D.φ) '' (D.ψ '' A.C)=K)
    (hY:Y⊆Kᶜ)
    (hFib:∀z∈S (A.h/2),∀w∈S (A.h/2),A.P z=A.P w→∃n:ℤ,w=z+n):
    let σ:=A.Q∘D.φ
    let X:=D.ψ '' A.C
    (∀s≤A.h,σ '' Lower X R.P s=Lower K A.P s)∧
    InjOn σ (Lower X R.P (A.h/2))∧
    ∀{s:ℝ},s≤A.h/2→∀v∈Lower X R.P (A.h/2),
      (σ v∈Lower K A.P s↔v∈Lower X R.P s):=by
  intro σ X
  have hImgs:∀s≤A.h,σ '' Lower X R.P s=Lower K A.P s:=by
    intro s hs
    unfold Lower
    rw[image_union,hCap,image_image]
    congr 1
    exact image_congr (fun z hz=>hRing z (S_mono (by rw[hR];exact hs) hz))
  have hInj:InjOn σ (Lower X R.P (A.h/2)):=by
    intro v hv w hw he
    have hh:=A.U.af.h_pos
    rcases hv with hv|⟨t,ht,rfl⟩
    · rcases hw with hw|⟨u,hu,rfl⟩
      · obtain ⟨p,hp,rfl⟩:=hv
        obtain ⟨q,hq,rfl⟩:=hw
        change A.Q (D.φ (D.ψ p))=A.Q (D.φ (D.ψ q)) at he
        rw[D.left _ (A.CD hp),D.left _ (A.CD hq)] at he
        exact congrArg D.ψ (A.Qcap.injOn hp hq he)
      · have hW:σ (R.P u)=A.P u:=hRing _ (S_mono (by rw[hR];linarith) hu)
        have hV:σ v∈K:=hCap ▸ mem_image_of_mem σ hv
        have hU:σ (R.P u)∉K:=by rw[hW];exact hY (A.U.af.maps (S_mono (by linarith) hu))
        exact False.elim (hU (he ▸ hV))
    · rcases hw with hw|⟨u,hu,rfl⟩
      · have hT:σ (R.P t)=A.P t:=hRing _ (S_mono (by rw[hR];linarith) ht)
        have hW:σ w∈K:=hCap ▸ mem_image_of_mem σ hw
        have hU:σ (R.P t)∉K:=by rw[hT];exact hY (A.U.af.maps (S_mono (by linarith) ht))
        exact False.elim (hU (he.symm ▸ hW))
      · change A.Q (D.φ (R.P t))=A.Q (D.φ (R.P u)) at he
        have htR:t∈S R.h:=S_mono (by rw[hR];linarith) ht
        have huR:u∈S R.h:=S_mono (by rw[hR];linarith) hu
        rw[hRing t htR,hRing u huR] at he
        obtain ⟨n,hn⟩:=hFib _ ht _ hu he
        rw[hn,R.chart.af.per htR n]
  refine ⟨hImgs,hInj,?_⟩
  intro s hs v hv
  constructor
  · intro h
    have hS:=hImgs s (hs.trans (by linarith [A.U.af.h_pos]))
    obtain ⟨w,hw,he⟩:=hS.symm ▸ h
    exact (hInj hv (Lower.mono hs hw) he.symm).symm ▸ hw
  · intro h
    exact hImgs s (hs.trans (by linarith [A.U.af.h_pos])) ▸ mem_image_of_mem σ h

end GeneralMultibrot.ActualB10BoundedPathClass
