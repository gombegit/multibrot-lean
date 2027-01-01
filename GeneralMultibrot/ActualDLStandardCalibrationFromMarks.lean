/-
All standard side calibrations from the true exact global ordinary
return μ and the exact complete finite marked source preimages.
The chosen target full-tree list is the actual free-side interval
image of one target petal's finite ordinary marks. Every selected
source interval and arbitrary integer translate then returns
over one whole target side; no separate calibration assumption.
-/
module
public import GeneralMultibrot.ActualDLTargetSideList
public import GeneralMultibrot.ActualDLExactGlobalInverseMarks
public import GeneralMultibrot.ActualDLGlobalReturnRingCover

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.CanonicalIdeal
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000

/-- Every true source backward free-side transition has the exact
whole-target-side return with its genuine deck translate. -/
theorem actual_standard_calibration_from_exact_global_marks
    {U K T V Q E:Set ℂ}
    (hU:IsOpen U)(hT:IsCompact T)(hTU:T⊆U)(hKT:K⊆T)
    (hV:IsOpen V)(hE:IsCompact E)(hEV:E⊆V)(hQE:Q⊆E)
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C₀:RingCoordinates V Q)(C:RingCoordinates V E)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RC:ReflectedOrdinaryEnd C₀.theta C₀.P C₀.h)
    {Js Jt:ℂ→ℂ}(Jsd:DifferentiableOn ℂ Js (S B.h))(Jsm:MapsTo Js (S B.h) (S A.h))
    (Jsi:InjOn Js (S B.h))(Jse:∀z∈S B.h,A.P (Js z)=B.P z)
    (JsIm:Js '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    (Jtd:DifferentiableOn ℂ Jt (S C.h))(Jtm:MapsTo Jt (S C.h) (S C₀.h))
    (Jti:InjOn Jt (S C.h))(Jte:∀z∈S C.h,C₀.P (Jt z)=C.P z)
    (Jtp:∀z∈S C.h,Jt (z+1)=Jt z+1)
    (JtIm:Jt '' S C.h=S C₀.h∩(C₀.P ⁻¹'E)ᶜ)
    {f:ℂ→ℂ}{D:ℕ}(R:ActualWaveReturnCover B C f D)
    {μ:ℝ→ℝ}(μc:Continuous μ)(μm:StrictMono μ)
    {L:ℂ→ℂ}(hL:∀x:ℝ,Tendsto L (𝓝[S A.h] (x:ℂ)) (𝓝[S C₀.h] (μ x:ℂ)))
    (hComm:∀x:ℝ,∀ᶠ z in 𝓝[S A.h] (x:ℂ),C₀.P (L z)=f (A.P z))
    {m n:ℕ}(r s:ℕ→ℝ)
    (hr:∀i<m,r i<r (i+1))(hrp:r m=r 0+1)
    (hs:∀i<n,s i<s (i+1))(hsp:s n=s 0+1)
    {Cs Ct:Set ℂ}
    (hCs:∀x:ℝ,RA.axisPhase x∈Cs↔∃i:Fin m,∃l:ℤ,x=r i+l)
    (hCt:∀x:ℝ,RC.axisPhase x∈Ct↔∃i:Fin n,∃l:ℤ,x=s i+l)
    (hSrc:∀q∈closure (A.theta '' (T\K)),‖q‖=1→q∈Cs)
    (hTgt:∀q∈closure (C₀.theta '' (E\Q)),‖q‖=1→q∈Ct)
    (hMark:∀x:ℝ,RA.axisPhase x∈Cs↔RC.axisPhase (μ x)∈Ct)
    (W:TargetFreeSideList C₀ C Jt (n:=n) s):
    ∀(i:Fin m)(j:ℤ)(b:ℝ→ℝ),
      StrictMonoOn b (Ioo (r i+j) (r (i+1)+j))→
      (∀x∈Ioo (r i+j) (r (i+1)+j),Tendsto Js (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ)))→
      ∃ℓ:Fin n,∃p:ℤ,∀z∈Ioo (W.u ℓ) (W.v ℓ),
        ∃w∈Ioo (r i+j) (r (i+1)+j),R.ν (b w)=z+(p:ℝ):=by
  intro i j b _ hBack
  obtain ⟨ℓ,p,_,_,hImg⟩:=actual_consecutive_marked_side_return RA RC r s hr hrp hs hsp hCs hCt μc μm hMark i j
  obtain ⟨bt,btc,btL,btImg,hFreeT⟩:=actual_shifted_target_free_side hV hE hEV hQE C₀ C RC
    Jtd Jtm Jti Jte Jtp JtIm hs hsp hCt hTgt W ℓ p
  let a:=r i+(j:ℝ)
  let c:=r (i+1)+(j:ℝ)
  let I₁:=Ioo (s ℓ+(p:ℝ)) (s (ℓ+1)+(p:ℝ))
  have hab:a<c:=by dsimp [a,c];linarith [hr i i.isLt]
  have hFreeS:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (T\K)):=fun x hx h=>
    actual_sorted_interval_mark_free RA r hr hrp hCs hx (hSrc _ h (RA.axisPhase_norm x))
  have hMap:MapsTo μ (Ioo a c) I₁:=by
    intro x hx
    change μ x∈Ioo (s ℓ+(p:ℝ)) (s (ℓ+1)+(p:ℝ))
    rw [←hImg]
    exact mem_image_of_mem μ hx
  have hOnto:(bt∘μ) '' Ioo a c=Ioo (W.u ℓ+p) (W.v ℓ+p):=by rw [image_comp,hImg,btImg]
  obtain ⟨p',hp'⟩:=actual_standard_return_calibration_from_local_germ hU hT hTU hKT A B C₀ C RA RC
    Jsd Jsm Jsi Jti Jse Jte JsIm JtIm R.Fm R.Fe hab btc μc.continuousOn R.νc hMap
    btL R.νL (fun x hx=>hL x) (fun x hx=>hComm x) hFreeS hFreeT hOnto b hBack
  exact ⟨ℓ,p',hp'⟩

end GeneralMultibrot.ActualDLRealAttachment
