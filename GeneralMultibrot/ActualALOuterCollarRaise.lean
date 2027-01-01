/- Recovery of the physical upward radial clamp on an actual outer collar. -/
module
public import GeneralMultibrot.ActualALOuterFunnelContour
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function unitInterval
open scoped Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea
namespace GeneralMultibrot.ActualALOuterCollarRaise
set_option maxHeartbeats 2500000

def outerRadialLift (f:ℝ→ℝ)(z:ℂ):ℂ:=(z.re:ℂ)+(f z.im:ℂ)*Complex.I
lemma outerRadialLift_im (f:ℝ→ℝ)(z:ℂ):(outerRadialLift f z).im=f z.im:=by simp [outerRadialLift]
lemma outerRadialLift_deck (f:ℝ→ℝ)(z:ℂ)(t:ℤ):outerRadialLift f (z+t)=outerRadialLift f z+t:=by
  apply Complex.ext <;> simp [outerRadialLift]
lemma outerRadialLift_fixed {f:ℝ→ℝ}{z:ℂ}(hf:f z.im=z.im):outerRadialLift f z=z:=by
  rw [outerRadialLift,hf];exact Complex.re_add_im z

def raiseHeight (r:ℝ)(s:unitInterval)(t:ℝ):ℝ:=
  (1-(s:ℝ))*t+(s:ℝ)*max t (2*r)

lemma raise_zero (r t:ℝ):raiseHeight r 0 t=t:=by simp [raiseHeight]
lemma raise_ge (r:ℝ)(s:unitInterval)(t:ℝ):t≤raiseHeight r s t:=by
  unfold raiseHeight
  have hs:0≤(s:ℝ):=s.property.1
  nlinarith [mul_nonneg hs (sub_nonneg.mpr (le_max_left t (2*r)))]
lemma raise_lt {r R t:ℝ}(hrR:2*r<R)(ht:t<R)(s:unitInterval):raiseHeight r s t<R:=by
  have hs:0≤(s:ℝ):=s.property.1
  have hs1:(s:ℝ)≤1:=s.property.2
  have hmax:max t (2*r)<R:=max_lt ht hrR
  unfold raiseHeight
  rcases lt_or_eq_of_le hs1 with h|h
  · nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr ht),mul_nonneg hs (sub_nonneg.mpr hmax.le)]
  · simp [h,hmax]
lemma raise_fixed {r t:ℝ}(h:2*r≤t)(s:unitInterval):raiseHeight r s t=t:=by
  unfold raiseHeight;rw [max_eq_left h];ring

def raise {U:Set ℂ}{P:ℂ→ℂ}{r R:ℝ}(s:unitInterval)(x:U):ℂ:=
  if hx:(x:ℂ)∈P '' S R then P (outerRadialLift (raiseHeight r s) (Classical.choose hx)) else x

variable {U Y:Set ℂ}{P:ℂ→ℂ}{h r R:ℝ}(A:AF Y (outerF U) P h)
variable (hr:0<r)(hrR:2*r<R)(hRh:R<h)
variable (hFib:∀z∈S R,∀w∈S R,P z=P w→∃n:ℤ,w=z+n)
include A hr hrR hRh hFib in
theorem raise_formula (s:unitInterval){x:U}{z:ℂ}(hz:z∈S R)(he:P z=(x:ℂ)):
    raise (P:=P) (r:=r) (R:=R) s x=P (outerRadialLift (raiseHeight r s) z):=by
  have hx:(x:ℂ)∈P '' S R:=⟨z,hz,he⟩
  unfold raise
  rw [dif_pos hx]
  let w:=Classical.choose hx
  have hw:w∈S R:=(Classical.choose_spec hx).1
  have hew:P w=(x:ℂ):=(Classical.choose_spec hx).2
  obtain ⟨n,hn⟩:=hFib z hz w hw (he.trans hew.symm)
  have hnew:outerRadialLift (raiseHeight r s) z∈S h:=by
    change (outerRadialLift (raiseHeight r s) z).im∈Ioo 0 h
    rw [outerRadialLift_im]
    exact ⟨hz.1.trans_le (raise_ge _ _ _),(raise_lt hrR hz.2 s).trans hRh⟩
  change P (outerRadialLift (raiseHeight r s) w)=_
  rw [hn,outerRadialLift_deck,A.per hnew]

include A hr hrR hRh hFib in
theorem actual_raise_continuous {V W:Set ℂ}
    (hVo:IsOpen V)(hWo:IsOpen W)(hVW:closure V⊆W)
    (hVe:U\closure V=P '' S R)(hWe:U\closure W=P '' S (2*r)):
    Continuous (fun q:unitInterval×U=>raise (P:=P) (r:=r) (R:=R) q.1 q.2):=by
  let B:Set U:=Subtype.val ⁻¹' (P '' S R)
  have hSub:S R⊆S h:=fun z hz=>⟨hz.1,hz.2.trans hRh⟩
  have hBo:IsOpen B:=(image_open A (isOpen_S R) hSub).preimage continuous_subtype_val
  let Q:S R→B:=fun z=>⟨⟨P z,(hVe.symm ▸ (show P z∈P '' S R from ⟨z,z.property,rfl⟩)).1⟩,⟨z,z.property,rfl⟩⟩
  have hQs:Surjective Q:=by
    intro x
    obtain ⟨z,hz,e⟩:=x.property
    exact ⟨⟨z,hz⟩,Subtype.ext (Subtype.ext e)⟩
  have hQc0:Continuous (fun z:S R=>P z):=continuousOn_iff_continuous_domRestrict.1 (A.diff.continuousOn.mono hSub)
  have hQc:Continuous Q:=(hQc0.subtype_mk _).subtype_mk _
  have hQo:IsOpenMap Q:=by
    intro E hE
    let O:Set ℂ:=Subtype.val '' E
    have hOo:IsOpen O:=(isOpen_S R).isOpenMap_subtype_val E hE
    have hOh:O⊆S h:=fun z hz=>by obtain ⟨v,hv,rfl⟩:=hz;exact hSub v.property
    have hEq:Q '' E=(fun x:B=>(x.val:ℂ)) ⁻¹' (P '' O):=by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩;exact ⟨z,⟨z,hz,rfl⟩,rfl⟩
      · rintro ⟨z,⟨v,hv,rfl⟩,he⟩;exact ⟨v,hv,Subtype.ext (Subtype.ext he)⟩
    rw [hEq]
    exact (image_open A hOo hOh).preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hQ:IsOpenQuotientMap Q:=⟨hQs,hQc,hQo⟩
  let F:unitInterval×U→ℂ:=fun q=>raise (P:=P) (r:=r) (R:=R) q.1 q.2
  let G:unitInterval×B→ℂ:=fun q=>F (q.1,q.2.val)
  have hGc:Continuous G:=by
    apply (IsOpenQuotientMap.id.prodMap hQ).isQuotientMap.continuous_iff.2
    have he:G∘(Prod.map id Q)=fun q:unitInterval×S R=>P (outerRadialLift (raiseHeight r q.1) q.2):=by
      funext q;exact raise_formula A hr hrR hRh hFib q.1 q.2.property rfl
    rw [he]
    have hC:Continuous (fun q:unitInterval×S R=>outerRadialLift (raiseHeight r q.1) q.2):=by
      unfold outerRadialLift raiseHeight;fun_prop
    exact A.diff.continuousOn.comp_continuous hC (fun q=>by
      change (outerRadialLift (raiseHeight r q.1) q.2).im∈Ioo 0 h
      rw [outerRadialLift_im]
      exact ⟨q.2.property.1.trans_le (raise_ge _ _ _),(raise_lt hrR q.2.property.2 q.1).trans hRh⟩)
  have hOn:ContinuousOn F (Prod.snd ⁻¹' B):=by
    apply continuousOn_iff_continuous_restrict.2
    let R':(Prod.snd ⁻¹' B:Set (unitInterval×U))→unitInterval×B:=fun q=>⟨q.val.1,⟨q.val.2,q.property⟩⟩
    have hR'c:Continuous R':=by unfold R';fun_prop
    exact hGc.comp hR'c
  apply continuous_iff_continuousAt.2
  intro x
  by_cases hx:x.2∈B
  · exact hOn.continuousAt ((hBo.preimage continuous_snd).mem_nhds hx)
  · have hxV:(x.2:ℂ)∈closure V:=by
      by_contra hn
      apply hx
      change (x.2:ℂ)∈P '' S R
      exact hVe ▸ (show (x.2:ℂ)∈U\closure V from ⟨x.2.property,hn⟩)
    have hxW:(x.2:ℂ)∈W:=hVW hxV
    have hIdentity:∀y:unitInterval×U,(y.2:ℂ)∈W→F y=(y.2:ℂ):=by
      intro y hy
      by_cases hL:(y.2:ℂ)∈P '' S R
      · obtain ⟨z,hz,e⟩:=hL
        have hzr:2*r≤z.im:=by
          by_contra! hn
          have hExt:(y.2:ℂ)∈P '' S (2*r):=⟨z,⟨hz.1,hn⟩,e⟩
          exact (hWe.symm ▸ hExt).2 (subset_closure hy)
        rw [show F y=raise (P:=P) (r:=r) (R:=R) y.1 y.2 from rfl,
          raise_formula A hr hrR hRh hFib y.1 hz e,outerRadialLift_fixed (raise_fixed hzr y.1),e]
      · exact dif_neg hL
    have hCont:Continuous (fun q:unitInterval×U=>(q.2:ℂ)):=continuous_subtype_val.comp continuous_snd
    exact hCont.continuousAt.congr ((hCont.continuousAt.tendsto.eventually (hWo.mem_nhds hxW)).mono (fun y hy=>(hIdentity y hy).symm))

end GeneralMultibrot.ActualALOuterCollarRaise
