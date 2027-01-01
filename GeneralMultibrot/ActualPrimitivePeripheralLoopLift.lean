/- Reconstructed direct all-degree peripheral loop comparison. Actual
low AF fibers determine a cyclic covering after rotating the strip.
A zero terminal displacement gives an explicit contraction in the
physical region; this is used to eliminate new target labels. -/
module
public import GeneralMultibrot.ActualPrimitivePeripheralSquareTrack
public import GeneralMultibrot.CanonicalActualAnnularChart
public import GeneralMultibrot.AnnularCollarCover
@[expose] public section
noncomputable section
open Set Topology Filter Function Complex Metric
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S S_mono)
open GeneralMultibrot.CanonicalFullContinuum (rotate_to_horizontal rotate_to_vertical)
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.BoundedLocalBranches (strip_open)
open GeneralMultibrot.BoundedUniversalCoverCore (DCov)
open GeneralMultibrot.AnnularTurnLift (AnnularStripCover)
open GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualPrimitivePeripheralSquareTrack
namespace GeneralMultibrot.ActualPrimitivePeripheralLoopLift
set_option maxHeartbeats 2400000
local notation "I₀"=>unitInterval

/-- Actual physical free loop homotopy, with every intermediate loop
closed. No basepoint fixation is postulated. -/
def LoopHom (Y:Set ℂ)(a b:C(I₀,ℂ)):Prop:=
  ∃ Q:C(I₀×I₀,ℂ),(∀z,Q z∈Y)∧(∀t:I₀,Q (0,t)=a t)∧
    (∀t:I₀,Q (1,t)=b t)∧∀s:I₀,Q (s,1)=Q (s,0)

def ConstLoop (Y:Set ℂ)(a:C(I₀,ℂ)):Prop:=
  ∃x:ℂ,LoopHom Y a (ContinuousMap.const I₀ x)

theorem actual_rotated_cover {Y:Set ℂ}{N:Filter ℂ}{P:ℂ→ℂ}{h:ℝ}
    (A:AF Y N P h)(hY:IsOpen Y):AnnularStripCover h Y (fun z=>P (I*z)):=by
  have D : DCov (S h) P Y := ⟨A.diff,A.maps,A.deriv_ne,
    fun f fd fm a ha b hb he=>A.lift _ isOpen_ball (convex_ball _ _) f fd fm a ha b hb he⟩
  have R : DCov (verticalStrip h) (fun z=>I*z) (S h) := DCov.of_inv
    (strip_open h) (by fun_prop) (by fun_prop) rotate_to_horizontal rotate_to_vertical
    (fun z _=>by linear_combination (-z)*I_sq) (fun z _=>by linear_combination (-z)*I_sq)
  have C : DCov (verticalStrip h) (P ∘ fun z=>I*z) Y := D.comp (isOpen_S _) (strip_open _) R
  refine ⟨A.h_pos,C.maps,C.isCov (strip_open _) hY,C.diff,C.der,fun z hz=>?_⟩
  change P (I*(z+I))=P (I*z)
  rw [show I*(z+I)=I*z+(-1:ℤ) by push_cast; linear_combination I_sq]
  exact A.per (rotate_to_horizontal hz) (-1)

/-- Every closed path in the sufficiently low physical collar has a
literal lift entirely in the same low strip. Both endpoints differ
by a genuine integer translation. -/
theorem actual_low_loop_lift {Y:Set ℂ}{N:Filter ℂ}{P:ℂ→ℂ}{h:ℝ}
    (A:AF Y N P h)(hY:IsOpen Y):
    ∃ε>0,ε≤h∧∀δ:ℝ,0<δ→δ≤ε→∀a:C(I₀,ℂ),(∀t,a t∈P ''S δ)→a 1=a 0→
      ∃ α:C(I₀,ℂ),∃n:ℤ,(∀t,α t∈S δ)∧(∀t,P (α t)=a t)∧α 1=α 0+n:=by
  obtain ⟨κ,hκ,hF⟩:=A.inj
  let ε:=min h κ
  refine ⟨ε,lt_min A.h_pos hκ,min_le_left _ _,?_⟩
  intro δ hδ hδε a ha hLoop
  have hδh:δ≤h:=hδε.trans (min_le_left _ _)
  have hδκ:δ≤κ:=hδε.trans (min_le_right _ _)
  let B:=actual_rotated_cover A hY
  have hs:verticalStrip δ⊆verticalStrip h:=fun z hz=>⟨hz.1,hz.2.trans_le hδh⟩
  have hf : ∀ z∈verticalStrip δ,∀ w∈verticalStrip δ,P (I*z)=P (I*w)→
      ∃ n : ℤ,w=z+(n:ℂ)*I := by
    intro z hz w hw he
    have hez:(I*z).im<κ:=by simpa [mul_im] using hz.2.trans_le hδκ
    have hew:(I*w).im<κ:=by simpa [mul_im] using hw.2.trans_le hδκ
    obtain ⟨n,hn⟩:=hF _ (rotate_to_horizontal (hs hz)) _ (rotate_to_horizontal (hs hw)) hez hew he
    refine ⟨-n,?_⟩
    push_cast
    linear_combination (-I)*hn + (w-z)*I_sq
  let X:=(fun z:ℂ=>P (I*z)) ''verticalStrip δ
  let C:AnnularStripCover δ X (fun z=>P (I*z)):=
    strip_cover_of_periodic_holo hδ (B.holo.mono hs) (fun z hz=>B.deriv_ne z (hs hz))
      (fun z hz=>B.period z (hs hz)) hf
  have haX(t:I₀):a t∈X:=by
    obtain ⟨w,hw,he⟩:=ha t
    exact ⟨-I*w,rotate_to_vertical hw,by change P (I*(-I*w))=a t;rw [show I*(-I*w)=w by linear_combination (-w)*I_sq];exact he⟩
  obtain ⟨q,hq,hq0⟩:=haX 0
  let b:C(I₀,X):=⟨fun t=>⟨a t,haX t⟩,a.continuous.subtype_mk _⟩
  haveI:ContractibleSpace I₀:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num,by norm_num⟩
  haveI:LocallyPathConnectedSpace I₀:=(convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  obtain ⟨L,⟨_,hLP⟩,_⟩:=C.cover.existsUnique_continuousMap_lifts b 0 ⟨q,hq⟩ (Subtype.ext hq0)
  have hPr(t:I₀):P (I*(L t:ℂ))=a t:=congrArg Subtype.val (congrFun hLP t)
  obtain ⟨n,hn⟩:=hf (L 0) (L 0).property (L 1) (L 1).property (by rw [hPr,hPr,hLoop])
  let α:C(I₀,ℂ):=⟨fun t=>I*(L t:ℂ),continuous_const.mul (continuous_subtype_val.comp L.continuous)⟩
  refine ⟨α,-n,fun t=>rotate_to_horizontal (L t).property,hPr,?_⟩
  change I*(L 1:ℂ)=I*(L 0:ℂ)+((-n:ℤ):ℂ)
  rw [hn];push_cast;linear_combination (n:ℂ)*I_sq

/-- A physical closed low-lift with zero translation is genuinely
freely contractible in the same region. -/
theorem actual_zero_translation_contracts {Y:Set ℂ}{N:Filter ℂ}{P:ℂ→ℂ}{h:ℝ}
    (A:AF Y N P h){a α:C(I₀,ℂ)}(hα:∀t,α t∈S h)
    (hPr:∀t,P (α t)=a t)(hEq:α 1=α 0):ConstLoop Y a:=by
  let L:I₀×I₀→ℂ:=fun z=>blend z.1 (α z.2) (α 0)
  have hL:Continuous L:=by unfold L blend;fun_prop
  have hm(z:I₀×I₀):L z∈S h:=blend_mem (hα z.2) (hα 0) z.1
  let Q:C(I₀×I₀,ℂ):=⟨P ∘ L,A.diff.continuousOn.comp_continuous hL hm⟩
  refine ⟨a 0,Q,fun z=>A.maps (hm z),?_,?_,?_⟩
  · intro t;change P (blend 0 (α t) (α 0))=_;rw [blend_zero,hPr]
  · intro t;change P (blend 1 (α t) (α 0))=_;rw [blend_one,hPr];rfl
  · intro s;change P (blend s (α 1) (α 0))=P (blend s (α 0) (α 0));rw [hEq]
end GeneralMultibrot.ActualPrimitivePeripheralLoopLift
#print axioms GeneralMultibrot.ActualPrimitivePeripheralLoopLift.actual_low_loop_lift
#print axioms GeneralMultibrot.ActualPrimitivePeripheralLoopLift.actual_zero_translation_contracts
