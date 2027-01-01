/- Exact same checked physical outer collar raise, recording fixed points off the actual support. -/
module
public import GeneralMultibrot.ActualALOuterCollarRetraction
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function unitInterval
open scoped Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualALOuterFunnelContour
open GeneralMultibrot.ActualALOuterCollarRaise
namespace GeneralMultibrot.ActualALOuterFixedRetraction
open GeneralMultibrot.ActualALOuterCollarRetraction
set_option maxHeartbeats 2800000
variable {U Y:Set ℂ}{P:ℂ→ℂ}{h r R:ℝ}(A:AF Y (outerF U) P h)
variable (hY:Y⊆U)(hr:0<r)(hrR:2*r<R)(hRh:R<h)
variable (hFib:∀z∈S R,∀w∈S R,P z=P w→∃n:ℤ,w=z+n)
variable {V W V₀:Set ℂ}
variable (hV:TauCeti.IsJordanDomain V)(hW:TauCeti.IsJordanDomain W)(hV₀:TauCeti.IsJordanDomain V₀)
variable (hVU:closure V⊆U)(hWU:closure W⊆U)(hV₀U:closure V₀⊆U)
variable (hVe:U\closure V=P '' S R)(hWe:U\closure W=P '' S (2*r))(hV₀e:U\closure V₀=P '' S r)
variable (hWFr:frontier W=(fun x:ℝ=>P ((x:ℂ)+(((2*r:ℝ):ℂ))*Complex.I)) '' Icc 0 1)
variable (hV₀Fr:frontier V₀=(fun x:ℝ=>P ((x:ℂ)+(r:ℂ)*Complex.I)) '' Icc 0 1)

include hY hr hrR hRh hFib hV hW hV₀ hVU hVe hWe hV₀e hWFr hV₀Fr A in
theorem actual_outer_punctured_fixed_retraction {Z:Set ℂ}(hZ:Z⊆U\Y):
    let X:=U\Z
    let small: Set ↥X := Subtype.val ⁻¹' V₀
    ∃T:C(unitInterval×X,X),(∀x:X,T (0,x)=x)∧(∀x:X,T (1,x)∈small)∧
      (∀(s:unitInterval)(x:X),x∈small→T (s,x)∈small)∧
      (∀(s:unitInterval)(x:X),(x:ℂ)∉(P '' S R)→T (s,x)=x)∧
      ∀(s:unitInterval)(x:X),(x:ℂ)∈(P '' S R)→(T (s,x):ℂ)∈(P '' S R):=by
  intro X small
  let f:unitInterval×X→ℂ:=fun q=>raise (P:=P) (r:=r) (R:=R) q.1 ⟨q.2,q.2.2.1⟩
  have hC:Continuous f:=(actual_raise_continuous A hr hrR hRh hFib hV.isOpen hW.isOpen
    (actual_outer_middle_nested hr hrR hW hVU hVe hWe hWFr) hVe hWe).comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  have hMap(q:unitInterval×X):f q∈X:=by
    by_cases hL:(q.2:ℂ)∈P '' S R
    · obtain ⟨z,hz,he⟩:=hL
      change raise (P:=P) (r:=r) (R:=R) q.1 ⟨q.2,q.2.2.1⟩∈X
      rw[raise_formula A hr hrR hRh hFib q.1 hz he]
      have hz':outerRadialLift (raiseHeight r q.1) z∈S h:=by
        change (outerRadialLift (raiseHeight r q.1) z).im∈Ioo 0 h;rw[outerRadialLift_im]
        exact ⟨hz.1.trans_le (raise_ge _ _ _),(raise_lt hrR hz.2 q.1).trans hRh⟩
      exact ⟨hY (A.maps hz'),fun h=> (hZ h).2 (A.maps hz')⟩
    · simpa only [f,raise,dif_neg hL] using q.2.2
  let T:C(unitInterval×X,X):=⟨fun q=>⟨f q,hMap q⟩,hC.subtype_mk _⟩
  refine ⟨T,?_,?_,?_,?_,?_⟩
  · intro x
    apply Subtype.ext
    change raise (P:=P) (r:=r) (R:=R) 0 ⟨x,x.2.1⟩=(x:ℂ)
    by_cases hL:(x:ℂ)∈P '' S R
    · obtain ⟨z,hz,he⟩:=hL
      rw[raise_formula A hr hrR hRh hFib 0 hz he,outerRadialLift_fixed (raise_zero _ _),he]
    · exact dif_neg hL
  · intro x
    change raise (P:=P) (r:=r) (R:=R) 1 ⟨x,x.2.1⟩∈V₀
    by_cases hL:(x:ℂ)∈P '' S R
    · obtain ⟨z,hz,he⟩:=hL
      rw[raise_formula A hr hrR hRh hFib 1 hz he]
      apply actual_inside_above A hY hr hrR hRh hFib hV₀ hVe hV₀e hV₀Fr
      · change (outerRadialLift (raiseHeight r 1) z).im∈Ioo 0 R;rw[outerRadialLift_im]
        exact ⟨hz.1.trans_le (raise_ge _ _ _),raise_lt hrR hz.2 1⟩
      · rw[outerRadialLift_im]
        change r<(1-(1:ℝ))*z.im+1*max z.im (2*r)
        simp only [sub_self,zero_mul,one_mul,zero_add]
        exact (show r<2*r by linarith).trans_le (le_max_right _ _)
    · rw[raise,dif_neg hL]
      have hx:(x:ℂ)∈closure V:=by by_contra hn;exact hL (hVe ▸ (show (x:ℂ)∈U\closure V from ⟨x.2.1,hn⟩))
      exact actual_outer_closure_nested hr hrR hV₀ hVU hVe hV₀e hV₀Fr hx
  · intro s x hx
    change raise (P:=P) (r:=r) (R:=R) s ⟨x,x.2.1⟩∈V₀
    by_cases hL:(x:ℂ)∈P '' S R
    · obtain ⟨z,hz,he⟩:=hL
      have hzr:r<z.im:=by
        by_contra! hn
        rcases lt_or_eq_of_le hn with ht|ht
        · exact (show P z∈U\closure V₀ from hV₀e.symm ▸ mem_image_of_mem _ (show z∈S r from ⟨hz.1,ht⟩)).2 (he.symm ▸ subset_closure hx)
        · have hZ:z=(z.re:ℂ)+(r:ℂ)*Complex.I:=by rw[←ht];exact (Complex.re_add_im z).symm
          have hA:=actual_outer_all_contour_values A hr (show r<h by linarith) hV₀Fr z.re
          have hFr:(x:ℂ)∈frontier V₀:=he ▸ (hZ.symm ▸ hA)
          exact (hV₀.isOpen.frontier_eq ▸ hFr).2 hx
      rw[raise_formula A hr hrR hRh hFib s hz he]
      apply actual_inside_above A hY hr hrR hRh hFib hV₀ hVe hV₀e hV₀Fr
      · change (outerRadialLift (raiseHeight r s) z).im∈Ioo 0 R;rw[outerRadialLift_im]
        exact ⟨hz.1.trans_le (raise_ge _ _ _),raise_lt hrR hz.2 s⟩
      · rw[outerRadialLift_im];exact hzr.trans_le (raise_ge _ _ _)
    · rw[raise,dif_neg hL];exact hx

  · intro s x hx
    apply Subtype.ext
    change raise (P:=P) (r:=r) (R:=R) s ⟨x,x.2.1⟩=(x:ℂ)
    exact dif_neg hx

  · intro s x hx
    obtain ⟨z,hz,he⟩:=hx
    change raise (P:=P) (r:=r) (R:=R) s ⟨x,x.2.1⟩∈P '' S R
    rw[raise_formula A hr hrR hRh hFib s hz he]
    refine ⟨outerRadialLift (raiseHeight r s) z,?_,rfl⟩
    change (outerRadialLift (raiseHeight r s) z).im∈Ioo 0 R
    rw[outerRadialLift_im]
    exact ⟨hz.1.trans_le (raise_ge _ _ _),raise_lt hrR hz.2 s⟩

end GeneralMultibrot.ActualALOuterFixedRetraction
