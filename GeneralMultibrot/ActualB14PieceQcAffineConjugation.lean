/-  Affine normalization of actual piece data preserves the SAME
based universal cover coordinate and uniform local QC bound. -/
module
public import GeneralMultibrot.ActualB14PieceQcRelativeMaps
public import GeneralMultibrot.ActualB13PieAffineNormalization
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex Filter
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualAKLSPolynomialQCLift
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 4400000
local notation "𝔻"=>ball (0:ℂ) 1

structure ExactAffineChart where
  e:ℂ≃ₜℂ
  a:ℂ
  c:ℂ
  ne:a≠0
  formula:∀z,e z=a*z+c

lemma ExactAffineChart.inverse_formula (A:ExactAffineChart)(z:ℂ):
    A.e.symm z=A.a⁻¹*z+-(A.a⁻¹*A.c):=by
  apply A.e.injective
  rw[A.e.apply_symm_apply,A.formula]
  field_simp [A.ne]
  ring

lemma ExactAffineChart.hol (A:ExactAffineChart):Differentiable ℂ A.e:=by
  have he:(A.e:ℂ→ℂ)=fun z=>A.a*z+A.c:=funext A.formula
  rw[he];fun_prop

lemma ExactAffineChart.invhol (A:ExactAffineChart):Differentiable ℂ A.e.symm:=by
  have he:(A.e.symm:ℂ→ℂ)=fun z=>A.a⁻¹*z+-(A.a⁻¹*A.c):=funext A.inverse_formula
  rw[he];fun_prop

lemma ExactAffineChart.deriv (A:ExactAffineChart)(z:ℂ):deriv A.e z=A.a:=by
  have he:(A.e:ℂ→ℂ)=fun z=>A.a*z+A.c:=funext A.formula
  rw[he]
  simpa only [mul_one] using ((hasDerivAt_id' z).const_mul A.a |>.add_const A.c).deriv

lemma ExactAffineChart.local (A:ExactAffineChart)(z:ℂ):BoundedLocalQC A.e z 1:=by
  obtain ⟨β,hβ,hK⟩:=actual_affine_QC_one A.ne A.c
  exact ⟨_,β,hβ,hK,Eventually.of_forall fun z=>(A.formula z).symm⟩

lemma ExactAffineChart.invlocal (A:ExactAffineChart)(z:ℂ):BoundedLocalQC A.e.symm z 1:=by
  obtain ⟨β,hβ,hK⟩:=actual_affine_QC_one (inv_ne_zero A.ne) (-(A.a⁻¹*A.c))
  exact ⟨_,β,hβ,hK,Eventually.of_forall fun z=>(A.inverse_formula z).symm⟩

def ExactAffineChart.symm (A:ExactAffineChart):ExactAffineChart:=⟨A.e.symm,A.a⁻¹,-(A.a⁻¹*A.c),inv_ne_zero A.ne,A.inverse_formula⟩

def actual_side_normalizer_affine (x:ℂ){s:ℝ}(hs:0<s):ExactAffineChart:=
  ⟨sideNormalizer x s hs,(s:ℂ)⁻¹,-((s:ℂ)⁻¹*x),inv_ne_zero (Complex.ofReal_ne_zero.2 hs.ne'),by
    intro z;rw[side_normalizer_formula];ring⟩

/-- Analytic universal covers transform by the actual affine chart,
without changing their normalized disk or lift coordinates. -/
theorem actual_affine_univ {O:Set ℂ}{p:ℂ→ℂ}(hp:Univ O p)(A:ExactAffineChart):Univ (A.e '' O) (A.e∘p):=by
  refine ⟨A.hol.differentiableOn.comp hp.diff (mapsTo_univ _ _),fun z hz=>mem_image_of_mem _ (hp.maps hz),?_,?_⟩
  · intro z hz
    have hpd:=hp.diff.differentiableAt (isOpen_ball.mem_nhds hz)
    rw[deriv_comp z (A.hol _) hpd,A.deriv]
    exact mul_ne_zero A.ne (hp.deriv_ne z hz)
  · intro f hf hm u hu v hv he
    have hfd:DifferentiableOn ℂ (A.e.symm∘f) 𝔻:=A.invhol.differentiableOn.comp hf (mapsTo_univ _ _)
    have hm':MapsTo (A.e.symm∘f) 𝔻 O:=by
      intro z hz
      obtain ⟨w,hw,he⟩:=hm hz
      change A.e.symm (f z)∈O
      rw[←he,A.e.symm_apply_apply];exact hw
    have he':p v=(A.e.symm∘f) u:=by
      apply A.e.injective
      simpa only[Function.comp_apply,A.e.apply_symm_apply] using he
    obtain ⟨L,hL,hLm,hLe,hL0⟩:=hp.lift _ hfd hm' u hu v hv he'
    exact ⟨L,hL,hLm,fun z hz=>by change A.e (p (L z))=f z;rw[hLe z hz];simp,hL0⟩

def Region.affine {ι:Type*}{r:ℝ}(P:Region (ι:=ι) r)(A:ExactAffineChart):Region (ι:=ι) r:=
  ⟨A.e '' P.O,fun i=>A.e∘P.φ i,A.e∘P.p,A.e.isOpenMap _ P.opn,actual_affine_univ P.cover A⟩

def MarkedRegion.affine {ι:Type*}{r:ℝ}(P:MarkedRegion (ι:=ι) r)(A:ExactAffineChart):MarkedRegion (ι:=ι) r where
  toRegion:=P.toRegion.affine A
  u:=P.u
  um:=P.um
  proj:=by intro i;change A.e (P.p (P.u i))=A.e (P.φ i 1);rw[P.proj]

/-- Quantitative conjugation by exact affine homeomorphisms retains
both cover maps and the identical endpoint labels. -/
def RelativeMap.affine {ι:Type*}{r K:ℝ}{P Q:Region (ι:=ι) r}(H:RelativeMap P Q K)(A B:ExactAffineChart):
    RelativeMap (P.affine A) (Q.affine B) K where
  H:=B.e∘H.H∘A.e.symm
  I:=A.e∘H.I∘B.e.symm
  L:=H.L
  J:=H.J
  hH:=by
    have hm:MapsTo A.e.symm (A.e '' P.O) P.O:=by rintro _ ⟨w,hw,rfl⟩;simpa using hw
    exact B.e.continuous.continuousOn.comp (H.hH.comp A.e.symm.continuous.continuousOn hm) (mapsTo_univ _ _)
  hI:=by
    have hm:MapsTo B.e.symm (B.e '' Q.O) Q.O:=by rintro _ ⟨w,hw,rfl⟩;simpa using hw
    exact A.e.continuous.continuousOn.comp (H.hI.comp B.e.symm.continuous.continuousOn hm) (mapsTo_univ _ _)
  mH:=by rintro _ ⟨x,hx,rfl⟩;exact ⟨H.H x,H.mH hx,by simp⟩
  mI:=by rintro _ ⟨x,hx,rfl⟩;exact ⟨H.I x,H.mI hx,by simp⟩
  invH:=by rintro _ ⟨x,hx,rfl⟩;simp only[Function.comp_apply,A.e.symm_apply_apply,B.e.symm_apply_apply,H.invH _ hx]
  invI:=by rintro _ ⟨x,hx,rfl⟩;simp only[Function.comp_apply,A.e.symm_apply_apply,B.e.symm_apply_apply,H.invI _ hx]
  qH:=by
    rintro _ ⟨x,hx,rfl⟩
    have h1:=BoundedLocalQC.comp A.e.symm.continuous.continuousAt (A.invlocal (A.e x)) (by simpa only[A.e.symm_apply_apply] using H.qH x hx)
    have hh:ContinuousAt H.H (A.e.symm (A.e x)):=by rw[A.e.symm_apply_apply];exact H.hH.continuousAt (P.opn.mem_nhds hx)
    have h2:ContinuousAt (H.H∘A.e.symm) (A.e x):=hh.comp A.e.symm.continuous.continuousAt
    have h3:=BoundedLocalQC.comp h2 h1 (B.local (H.H (A.e.symm (A.e x))))
    simpa only[mul_one,one_mul] using h3
  qI:=by
    rintro _ ⟨x,hx,rfl⟩
    have h1:=BoundedLocalQC.comp B.e.symm.continuous.continuousAt (B.invlocal (B.e x)) (by simpa only[B.e.symm_apply_apply] using H.qI x hx)
    have hh:ContinuousAt H.I (B.e.symm (B.e x)):=by rw[B.e.symm_apply_apply];exact H.hI.continuousAt (Q.opn.mem_nhds hx)
    have h2:ContinuousAt (H.I∘B.e.symm) (B.e x):=hh.comp B.e.symm.continuous.continuousAt
    have h3:=BoundedLocalQC.comp h2 h1 (A.local (H.I (B.e.symm (B.e x))))
    simpa only[mul_one,one_mul] using h3
  collarH:=by intro i w hw hw';change B.e (H.H (A.e.symm (A.e (P.φ i w))))=B.e (Q.φ i w);rw[A.e.symm_apply_apply,H.collarH i w hw hw']
  collarI:=by intro i w hw hw';change A.e (H.I (B.e.symm (B.e (Q.φ i w))))=A.e (P.φ i w);rw[B.e.symm_apply_apply,H.collarI i w hw hw']
  hL:=H.hL
  hJ:=H.hJ
  mL:=H.mL
  mJ:=H.mJ
  pinL:=H.pinL
  pinJ:=H.pinJ
  sqL:=by intro z hz;change B.e (Q.p (H.L z))=B.e (H.H (A.e.symm (A.e (P.p z))));rw[A.e.symm_apply_apply,H.sqL _ hz]
  sqJ:=by intro z hz;change A.e (P.p (H.J z))=A.e (H.I (B.e.symm (B.e (Q.p z))));rw[B.e.symm_apply_apply,H.sqJ _ hz]
  invL:=H.invL
  invJ:=H.invJ

/-- Converse conjugation is definitionally the same lift, even when
the physical affine normalizers differ on source and target. -/
theorem actual_denormalize_relative_map {ι:Type*}{r K:ℝ}{P Q:Region (ι:=ι) r}
    (A B:ExactAffineChart)(D:RelativeMap (P.affine A) (Q.affine B) K):
    ∃H:RelativeMap P Q K,H.L=D.L:=by
  have hP:(P.affine A).affine A.symm=P:=by
    cases P with
    | mk O φ p opn cover=>
      apply Region.mk.injEq _ _ _ _ _ _ _ _ _ _ |>.mpr
      refine ⟨?_,?_,?_⟩
      · change A.e.symm '' (A.e '' O)=O;rw[←image_comp];simp
      · funext i z;change A.e.symm (A.e (φ i z))=φ i z;exact A.e.symm_apply_apply _
      · funext z;change A.e.symm (A.e (p z))=p z;exact A.e.symm_apply_apply _
  have hQ:(Q.affine B).affine B.symm=Q:=by
    cases Q with
    | mk O φ p opn cover=>
      apply Region.mk.injEq _ _ _ _ _ _ _ _ _ _ |>.mpr
      refine ⟨?_,?_,?_⟩
      · change B.e.symm '' (B.e '' O)=O;rw[←image_comp];simp
      · funext i z;change B.e.symm (B.e (φ i z))=φ i z;exact B.e.symm_apply_apply _
      · funext z;change B.e.symm (B.e (p z))=p z;exact B.e.symm_apply_apply _
  have retype {X Y:Region (ι:=ι) r}(hX:X=P)(hY:Y=Q)(E:RelativeMap X Y K):
      ∃H:RelativeMap P Q K,H.L=E.L:=by
    subst X;subst Y;exact ⟨E,rfl⟩
  exact retype hP hQ (D.affine A.symm B.symm)

end GeneralMultibrot.ActualB14PieceQc
