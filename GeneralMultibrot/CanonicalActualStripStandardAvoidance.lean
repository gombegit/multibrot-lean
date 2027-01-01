/-
Private general-degree Multibrot AL6.6. Apply actual simultaneous
proper-line avoidance in the actual canonical universal STRIP of
a physical multi-hole surface, not a separately postulated plane
model. The chosen two low/far lifted collar regions are preserved
exactly by the explicit plane-strip homeomorphism.
-/
module
public import GeneralMultibrot.CanonicalActualSimultaneousStandardAvoidance
public import GeneralMultibrot.ActualStandardRadialEmbedding
public import GeneralMultibrot.CanonicalActualProperClassHomotopy
public import GeneralMultibrot.CanonicalAllMarkedWidthMonotonicity

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualStandardRadialEmbedding GeneralMultibrot.CanonicalActualSimultaneousStandardAvoidance
noncomputable section
namespace GeneralMultibrot.CanonicalActualStripStandardAvoidance
set_option maxHeartbeats 1100000

/-- Actual plane homeomorphism of the canonical horizontal strip. -/
def actual_plane_canonical_strip {h:ℝ}(hh:0<h):ℂ≃ₜ S h:=by
  let e:=realRadialHomeo hh
  let T:ℂ→S h:=fun z=>⟨(z.re:ℂ)+((e z.im:ℝ):ℂ)*I,by
    change ((z.re:ℂ)+((e z.im:ℝ):ℂ)*I).im∈Ioo 0 h
    simpa using (e z.im).2⟩
  let R:S h→ℂ:=fun z=>((z:ℂ).re:ℂ)+(e.symm ⟨(z:ℂ).im,z.2⟩:ℂ)*I
  refine {toFun:=T,invFun:=R,left_inv:=?_,right_inv:=?_,continuous_toFun:=?_,continuous_invFun:=?_
    }
  · intro z
    apply Complex.ext
    · simp [T,R]
    · have hq:(⟨((T z:ℂ)).im,(T z).2⟩:Ioo 0 h)=e z.im:=Subtype.ext (by simp [T])
      simp [R,hq]
  · intro z
    apply Subtype.ext
    apply Complex.ext
    · simp [T,R]
    · have hr:(R z).im=e.symm ⟨(z:ℂ).im,z.2⟩:=by simp [R]
      simp [T,hr]
  · exact ((Complex.continuous_ofReal.comp continuous_re).add (((Complex.continuous_ofReal.comp continuous_subtype_val).comp
      (e.continuous.comp continuous_im)).mul continuous_const)).subtype_mk _
  · exact (Complex.continuous_ofReal.comp (continuous_re.comp continuous_subtype_val)).add
      (((Complex.continuous_ofReal.comp e.symm.continuous).comp ((continuous_im.comp continuous_subtype_val).subtype_mk _)).mul continuous_const)

/-- True simultaneous standard-cut avoidance in the original
canonical universal strip, with actual chosen collar regions.
Each individual class supplies a finite lifted path staying off
one actual physical line, and the output avoids them ALL. -/
theorem actual_strip_all_standard_avoidance {ι:Type*}[Finite ι]{Y:Set ℂ}{N:Filter ℂ}{P:ℂ→ℂ}{h:ℝ}
    (A:AF Y N P h)(hY:IsOpen Y)(ℓ:ι→ℝ→Y)
    (hℓ:∀i,IsClosedEmbedding (ℓ i))(hDis:∀i j,i≠j→Disjoint (range (ℓ i)) (range (ℓ j)))
    {U V:Set (S h)}(hU:IsOpen U)(hUc:IsPreconnected U)(hUn:U.Nonempty)
    (hV:IsOpen V)(hVc:IsPreconnected V)(hVn:V.Nonempty)
    (hIndividual:∀i,∃u∈U,∃v∈V,∃γ:Path u v,∀t,(A.maps.restrict:S h→Y) (γ t)∉range (ℓ i)):
    ∃u∈U,∃v∈V,∃γ:Path u v,∀t,(A.maps.restrict:S h→Y) (γ t)∉⋃i,range (ℓ i):=by
  let e:=actual_plane_canonical_strip A.h_pos
  let q:ℂ→Y:=(A.maps.restrict:S h→Y)∘e
  have hq:IsCoveringMap q:=(A.actual_cover hY).comp_homeomorph e
  let U' := e.symm '' U
  let V' := e.symm '' V
  have hUo:IsOpen U':=e.symm.isOpenMap _ hU
  have hVo:IsOpen V':=e.symm.isOpenMap _ hV
  have hUc':IsPreconnected U':=hUc.image _ e.symm.continuous.continuousOn
  have hVc':IsPreconnected V':=hVc.image _ e.symm.continuous.continuousOn
  have hEach(i:ι):∃u∈U',∃v∈V',∃γ:Path u v,∀t,q (γ t)∉range (ℓ i):=by
    obtain ⟨u,hu,v,hv,γ,hγ⟩:=hIndividual i
    refine ⟨e.symm u,mem_image_of_mem _ hu,e.symm v,mem_image_of_mem _ hv,γ.map e.symm.continuous,?_⟩
    intro t
    change (A.maps.restrict:S h→Y) (e (e.symm (γ t)))∉range (ℓ i)
    rw [e.apply_symm_apply]
    exact hγ t
  obtain ⟨u,⟨u',hu,rfl⟩,v,⟨v',hv,rfl⟩,γ,hγ⟩:=actual_simultaneous_standard_avoidance hq ℓ hℓ hDis
    hUo hUc' (hUn.image _) hVo hVc' (hVn.image _) hEach
  let η:=γ.map e.continuous
  have hA:e (e.symm u')=u':=e.apply_symm_apply _
  have hB:e (e.symm v')=v':=e.apply_symm_apply _
  refine ⟨u',hu,v',hv,η.cast hA.symm hB.symm,?_⟩
  intro t
  exact hγ t

end GeneralMultibrot.CanonicalActualStripStandardAvoidance
