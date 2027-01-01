/- Actual adjacent inverse proper-class transfer across an older
center complement. It uses the real global homotopy, actual
peripheral source generators, and exact finite-middle compact
representatives; no properness of that global ordinary homotopy
is assumed. The same two true physical old labels are retained. -/
module
public import GeneralMultibrot.ActualPrimitiveAdjacentEndInput
public import GeneralMultibrot.ActualPrimitiveMiddleProperClass
@[expose] public section
noncomputable section
open Set Topology Function Metric
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitivePeripheralCompressedSystem
open GeneralMultibrot.ActualPrimitivePeripheralLowNeighborhood
open GeneralMultibrot.ActualPrimitiveAdjacentEndInput
open GeneralMultibrot.ActualPrimitiveMiddleProperClass
open GeneralMultibrot.PrimitivePhysicalSegmentDecomposition (lerpParam lerp_zero lerp_one)
namespace GeneralMultibrot.ActualPrimitiveAdjacentProperClass
set_option maxHeartbeats 5000000

theorem middleJ_cont(l r:J)(hlr:(l:ℝ)<r):Continuous (middleJ l r hlr):=by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp (lerpParam (clos l) (clos r)).continuous
@[simp] lemma middleJ_zero(l r:J)(hlr:(l:ℝ)<r):middleJ l r hlr 0=l:=by
  apply Subtype.ext;change (lerpParam (clos l) (clos r) 0:ℝ)=l;rw [lerp_zero];rfl
@[simp] lemma middleJ_one(l r:J)(hlr:(l:ℝ)<r):middleJ l r hlr 1=r:=by
  apply Subtype.ext;change (lerpParam (clos l) (clos r) 1:ℝ)=r;rw [lerp_one];rfl

variable {n:ℕ}(hn:2≤n)(E:Fin n→ℂ≃ₜℂ)(B:Fin n→ℝ)
variable (hB:∀k,1<B k)(hDis:Pairwise (Disjoint on broad E B))
variable (hConn:∀i,IsPreconnected (disk E i))(hFull:∀i,IsPreconnected (disk E i)ᶜ)
variable (hNon:∀i,(disk E i).Nontrivial)
variable {X₀ X₁:Set ℂ}(hX:X₁⊆X₀){A:ℝ × ℂ→ℂ}
variable (hAc:ContinuousOn A (Icc 0 1 ×ˢX₁))(hA:MapsTo A (Icc 0 1 ×ˢX₁) (ext E))
variable {f₀ f₁ g₀:ℂ→ℂ}
variable (hf₀:∀z∈X₁,A (0,z)=f₀ z)(hf₁:∀z∈X₁,A (1,z)=f₁ z)
variable (hf₀c:ContinuousOn f₀ X₁)(hf₁c:ContinuousOn f₁ X₁)
variable (hg₀:ContinuousOn g₀ (ext E))(hgMap:MapsTo g₀ (ext E) X₀)
variable (hgInv:∀z∈X₀,g₀ (f₀ z)=z)
variable (w:J→ℂ)(hw:∀t,w t∈X₁)(hwc:Continuous w)
variable {i j:Fin n}(L:EndInput X₀ X₁ E w f₀ f₁ i)
variable (R:EndInput X₀ X₁ E (fun t=>w (revJ t)) f₀ f₁ j)

def β₀(t:J):ext E:=⟨f₀ (w t),by rw [←hf₀ _ (hw t)];exact hA ⟨by simp,hw t⟩⟩
def β₁(t:J):ext E:=⟨f₁ (w t),by rw [←hf₁ _ (hw t)];exact hA ⟨by simp,hw t⟩⟩
include hf₀c hwc in
lemma β₀_cont:Continuous (β₀ E hA hf₀ w hw):=
  ((hf₀c.comp_continuous hwc hw)).subtype_mk _
include hf₁c hwc in
lemma β₁_cont:Continuous (β₁ E hA hf₁ w hw):=
  ((hf₁c.comp_continuous hwc hw)).subtype_mk _

include hn hB hDis hConn hFull hNon hX hAc hf₀c hf₁c hg₀ hgMap hgInv hwc in
theorem actual_adjacent_proper_class:
    L.D'=disk E i∧R.D'=disk E j∧
    PHom (β₀ E hA hf₀ w hw) (β₁ E hA hf₁ w hw):=by
  let D:=disk E
  let O:Fin n→Set ℂ:=fun k=>E k ''ball 0 (B k)
  have hD:∀k,IsCompact (D k):=fun k=>(isCompact_closedBall (0:ℂ) 1).image (E k).continuous
  have hDDis:Pairwise (Disjoint on D):=fun k t hkt=>(hDis hkt).mono
    (image_mono (closedBall_subset_closedBall (hB k).le))
    (image_mono (closedBall_subset_closedBall (hB t).le))
  obtain ⟨P,h,H,Ex⟩:=actual_compressed_end_system hn D hD hConn hFull hNon hDDis
  have hY:IsOpen (physicalDomain (ball (0:ℂ) 1) (fun k=>C ''D k)):=
    isOpen_ball.sdiff (isClosed_iUnion_of_finite fun k=>((hD k).image C_cont).isClosed)
  have hLo(k:Fin n):Nonempty (Low D (P:=P) (h:=h) k (O k)):=
    actual_end_low D H Ex hY k ((E k).isOpenMap _ isOpen_ball)
      (image_mono (fun z hz=>mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (hB k))))
  let Lo:=fun k=>Classical.choice (hLo k)
  obtain ⟨hEL,hLo0,hLo1,δL,hδL,hTL⟩:=actual_ready_marked_end E O H hY Lo hX hAc hA hf₀ hf₁
    hg₀ hgMap hgInv w hw L
  obtain ⟨hER,hHi0,hHi1,δR,hδR,hTR⟩:=actual_ready_marked_end E O H hY Lo hX hAc hA hf₀ hf₁
    hg₀ hgMap hgInv (fun t=>w (revJ t)) (fun t=>hw _) R
  let b₀:=β₀ E hA hf₀ w hw
  let b₁:=β₁ E hA hf₁ w hw
  have hBLo0:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E b₀ i t‖<1+ε:=hLo0
  have hBLo1:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E b₁ i t‖<1+ε:=hLo1
  have hBHi0:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E b₀ j t‖<1+ε:=hHi0
  have hBHi1:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E b₁ j t‖<1+ε:=hHi1
  obtain ⟨a₀,ha₀,hA₀⟩:=hBLo0 (B i-1) (sub_pos.2 (hB i))
  obtain ⟨a₁,ha₁,hA₁⟩:=hBLo1 (B i-1) (sub_pos.2 (hB i))
  obtain ⟨z₀,hz₀,hZ₀⟩:=hBHi0 (B j-1) (sub_pos.2 (hB j))
  obtain ⟨z₁,hz₁,hZ₁⟩:=hBHi1 (B j-1) (sub_pos.2 (hB j))
  let u:=min (1/4:ℝ) (min δL (min a₀ a₁))/2
  let v:=min (1/4:ℝ) (min δR (min z₀ z₁))/2
  have hu:0<u:=half_pos (lt_min (by norm_num) (lt_min hδL (lt_min ha₀ ha₁)))
  have hv:0<v:=half_pos (lt_min (by norm_num) (lt_min hδR (lt_min hz₀ hz₁)))
  have hu1:u≤1/8:=by dsimp [u];linarith [min_le_left (1/4:ℝ) (min δL (min a₀ a₁))]
  have hv1:v≤1/8:=by dsimp [v];linarith [min_le_left (1/4:ℝ) (min δR (min z₀ z₁))]
  have huδ:u<δL:=by dsimp [u];linarith [(min_le_right (1/4:ℝ) (min δL (min a₀ a₁))).trans (min_le_left δL _)]
  have hvδ:v<δR:=by dsimp [v];linarith [(min_le_right (1/4:ℝ) (min δR (min z₀ z₁))).trans (min_le_left δR _)]
  have hua:u<a₀∧u<a₁:=by
    constructor <;> dsimp [u] <;> linarith [
      (min_le_right (1/4:ℝ) (min δL (min a₀ a₁))).trans ((min_le_right δL _).trans (min_le_left a₀ a₁)),
      (min_le_right (1/4:ℝ) (min δL (min a₀ a₁))).trans ((min_le_right δL _).trans (min_le_right a₀ a₁))]
  have hvz:v<z₀∧v<z₁:=by
    constructor <;> dsimp [v] <;> linarith [
      (min_le_right (1/4:ℝ) (min δR (min z₀ z₁))).trans ((min_le_right δR _).trans (min_le_left z₀ z₁)),
      (min_le_right (1/4:ℝ) (min δR (min z₀ z₁))).trans ((min_le_right δR _).trans (min_le_right z₀ z₁))]
  let l:J:=⟨u,hu,by linarith⟩
  let r:J:=⟨1-v,by linarith,by linarith⟩
  have hlr:(l:ℝ)<r:=by change u<1-v;linarith
  obtain ⟨vL,hvL,hvL0,hvL1,KL,hKL,hKL0,hKL1,hKLl,hKLr⟩:=hTL l huδ
  have hrV:(revJ r:ℝ)=v:=by change 1-(1-v)=v;ring
  obtain ⟨vR,hvR,hvR0,hvR1,KR,hKR,hKR0,hKR1,hKRl,hKRr⟩:=hTR (revJ r) (hrV ▸ hvδ)
  have hRev:revJ (revJ r)=r:=revJ_revJ r
  have hKR0':∀s:I₀,KR (0,s)=A ((s:ℝ),w r):=fun s=>by simpa only [hRev] using hKR0 s
  have hKRl':∀s:I₀,KR (s,0)=A (0,w r):=fun s=>by simpa [hRev] using hKRl s
  have hKRr':∀s:I₀,KR (s,1)=A (1,w r):=fun s=>by simpa [hRev] using hKRr s
  let M0:C(I₀×I₀,ℂ):=⟨fun z=>A ((z.1:ℝ),w (middleJ l r hlr z.2)),
    hAc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (hwc.comp ((middleJ_cont l r hlr).comp continuous_snd))) (fun z=>⟨z.1.property,hw _⟩)⟩
  have hM0(z:I₀×I₀):M0 z∈ext E:=hA ⟨z.1.property,hw _⟩
  have hL(s:I₀):KL (0,s)=M0 (s,0):=by change KL (0,s)=A ((s:ℝ),w (middleJ l r hlr 0));rw [middleJ_zero,hKL0]
  have hR(s:I₀):KR (0,s)=M0 (s,1):=by change KR (0,s)=A ((s:ℝ),w (middleJ l r hlr 1));rw [middleJ_one,hKR0']
  let M:=GeneralMultibrot.ActualPrimitiveTrackCorrectedMiddle.M M0 KL KR hL hR
  have hM(z:I₀×I₀):M z∈ext E:=GeneralMultibrot.ActualPrimitiveTrackCorrectedMiddle.M_maps M0 KL KR hM0 hKL hKR hL hR z
  have hML(s:I₀):M (s,0)∈broad E B i:=by
    change GeneralMultibrot.ActualPrimitiveTrackCorrectedMiddle.M M0 KL KR hL hR (s,0)∈_
    rw [GeneralMultibrot.ActualPrimitiveTrackCorrectedMiddle.M_left,hKL1]
    exact image_mono ball_subset_closedBall (hvL s).2
  have hMR(s:I₀):M (s,1)∈broad E B j:=by
    change GeneralMultibrot.ActualPrimitiveTrackCorrectedMiddle.M M0 KL KR hL hR (s,1)∈_
    rw [GeneralMultibrot.ActualPrimitiveTrackCorrectedMiddle.M_right,hKR1]
    exact image_mono ball_subset_closedBall (hvR s).2
  have hL0(t:I₀):KL (t,0)=M0 (0,0):=by change KL (t,0)=A (0,w (middleJ l r hlr 0));rw [middleJ_zero,hKLl] <;> simp
  have hL1(t:I₀):KL (t,1)=M0 (1,0):=by change KL (t,1)=A (1,w (middleJ l r hlr 0));rw [middleJ_zero,hKLr] <;> simp
  have hR0(t:I₀):KR (t,0)=M0 (0,1):=by change KR (t,0)=A (0,w (middleJ l r hlr 1));rw [middleJ_one,hKRl']
  have hR1(t:I₀):KR (t,1)=M0 (1,1):=by change KR (t,1)=A (1,w (middleJ l r hlr 1));rw [middleJ_one,hKRr']
  have hS0:=GeneralMultibrot.ActualPrimitiveTrackCorrectedMiddle.M_endpoint_slice
    M0 KL KR hL hR hL0 hL1 hR0 hR1 0 (Or.inl rfl)
  have hS1:=GeneralMultibrot.ActualPrimitiveTrackCorrectedMiddle.M_endpoint_slice
    M0 KL KR hL hR hL0 hL1 hR0 hR1 1 (Or.inr rfl)
  have hM00(t:I₀):M (0,t)=(b₀ (middleJ l r hlr (GeneralMultibrot.ActualPrimitiveTrackCorrectedMiddle.pause t)):ℂ):=by
    have he:=congrArg (fun g:C(I₀,ℂ)=>g t) hS0
    change M (0,t)=M0 (0,_) at he
    rw [he];change A (0,w _)=f₀ (w _);exact hf₀ _ (hw _)
  have hM11(t:I₀):M (1,t)=(b₁ (middleJ l r hlr (GeneralMultibrot.ActualPrimitiveTrackCorrectedMiddle.pause t)):ℂ):=by
    have he:=congrArg (fun g:C(I₀,ℂ)=>g t) hS1
    change M (1,t)=M0 (1,_) at he
    rw [he];change A (1,w _)=f₁ (w _);exact hf₁ _ (hw _)
  have hBL₀(t:J)(ht:(t:ℝ)≤l):(b₀ t:ℂ)∈broad E B i:=
    (mem_broad_iff E B i _).2 (by have he:=hA₀ t (ht.trans_lt hua.1);change ‖(E i).symm (b₀ t:ℂ)‖<1+(B i-1) at he;linarith)
  have hBL₁(t:J)(ht:(t:ℝ)≤l):(b₁ t:ℂ)∈broad E B i:=
    (mem_broad_iff E B i _).2 (by have he:=hA₁ t (ht.trans_lt hua.2);change ‖(E i).symm (b₁ t:ℂ)‖<1+(B i-1) at he;linarith)
  have hBR₀(t:J)(ht:(r:ℝ)≤t):(b₀ t:ℂ)∈broad E B j:=by
    have hvT:(revJ t:ℝ)≤v:=by change (1-v:ℝ)≤t at ht;change 1-(t:ℝ)≤v;linarith
    have he:=hZ₀ (revJ t) (hvT.trans_lt hvz.1)
    rw [qR,revJ_revJ] at he
    exact (mem_broad_iff E B j _).2 (by linarith)
  have hBR₁(t:J)(ht:(r:ℝ)≤t):(b₁ t:ℂ)∈broad E B j:=by
    have hvT:(revJ t:ℝ)≤v:=by change (1-v:ℝ)≤t at ht;change 1-(t:ℝ)≤v;linarith
    have he:=hZ₁ (revJ t) (hvT.trans_lt hvz.2)
    rw [qR,revJ_revJ] at he
    exact (mem_broad_iff E B j _).2 (by linarith)
  refine ⟨hEL,hER,?_⟩
  exact actual_corrected_middle_proper_class E B hB hDis i j l r hlr b₀ b₁
    (β₀_cont E hA hf₀ hf₀c w hw hwc) (β₁_cont E hA hf₁ hf₁c w hw hwc)
    hBL₀ hBR₀ hBL₁ hBR₁ hBLo0 hBHi0 hBLo1 hBHi1 M hM hML hMR hM00 hM11
end GeneralMultibrot.ActualPrimitiveAdjacentProperClass
#print axioms GeneralMultibrot.ActualPrimitiveAdjacentProperClass.actual_adjacent_proper_class
