/- From genuine local analytic collar corrections to a uniform
QC extension over a compact connected moving collar family.
No prior global extension of the moving members is assumed. -/
module
public import GeneralMultibrot.ActualAKLSLocalCollarCorrection

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.ActualAKLSLocalCollarCorrection
namespace GeneralMultibrot.ActualAKLSCompactCollarTubing
set_option maxHeartbeats 3000000

/-- One actual ambient homeomorphism between two marked curves,
fixing the complement of the permitted deformation region. -/
def CollarExtension (K S:Set ℂ)(u v:ℂ→ℂ)(A:ℝ):Prop:=
  ∃ H:ℂ→ℂ,∃ b:NoWanderingDomains.BeltramiCoeff,
    NoWanderingDomains.IsQCAnalytic H b∧b.K ≤ A∧
    (∀w∈K,H (u w)=v w)∧(∀z∉S,H z=z)

theorem collarExtension_comp {K S:Set ℂ}{u v w:ℂ→ℂ}{A B:ℝ}
    (hA:CollarExtension K S u v A)(hB:CollarExtension K S v w B):
    CollarExtension K S u w (A*B):=by
  obtain ⟨F,bF,hF,hFK,hFM,hFS⟩:=hA
  obtain ⟨G,bG,hG,hGK,hGM,hGS⟩:=hB
  obtain ⟨b,h,bK⟩:=actual_qc_comp_bound hG hF
  refine ⟨G∘F,b,h,bK.trans ?_,?_,?_⟩
  · rw [mul_comm A B]
    exact mul_le_mul hGK hFK (by linarith [bF.one_le_K]) (by linarith [bG.one_le_K])
  · intro z hz
    change G (F (u z))=w z
    rw [hFM z hz,hGM z hz]
  · intro z hz
    change G (F z)=z
    rw [hFS z hz,hGS z hz]

theorem collarExtension_mono {K S:Set ℂ}{u v:ℂ→ℂ}{A B:ℝ}
    (h:CollarExtension K S u v A)(hAB:A ≤ B):CollarExtension K S u v B:=by
  obtain ⟨F,b,hF,hFK,hFM,hFS⟩:=h
  exact ⟨F,b,hF,hFK.trans hAB,hFM,hFS⟩

theorem collarExtension_some_inverse {K S:Set ℂ}{u v:ℂ→ℂ}{A:ℝ}
    (h:CollarExtension K S u v A):∃ B:ℝ,CollarExtension K S v u B:=by
  obtain ⟨F,b,hF,hFK,hFM,hFS⟩:=h
  let e:=hF.1.1.homeomorph F
  have he:⇑e=F:=by funext z;exact IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨b',hb'⟩:=hF.inverse_isQCAnalytic
  refine ⟨b'.K,⇑e.symm,b',?_,le_rfl,?_,?_⟩
  · exact hb'
  · intro z hz
    have hh:e (u z)=v z:=by rw [he];exact hFM z hz
    rw [←hh,e.symm_apply_apply]
  · intro z hz
    have hh:e z=z:=by rw [he];exact hFS z hz
    conv_lhs=>rw [←hh]
    exact e.symm_apply_apply z

/-- The local equivalence relation around every parameter propagates
one seed extension to the full connected parameter space. Compactness
then gives one common genuine dilatation bound for all parameters. -/
theorem actual_uniform_collar_extensions {I:Type*}
    [TopologicalSpace I][CompactSpace I][ConnectedSpace I]
    {K S:Set ℂ}{g:ℂ→ℂ}{m:I→ℂ→ℂ}
    (i₀:I)(A₀:ℝ)(hSeed:CollarExtension K S g (m i₀) A₀)
    (hLocal:∀i:I,∃V:Set I,IsOpen V∧i∈V∧∀j∈V,CollarExtension K S (m i) (m j) 2):
    ∃A:ℝ,1 ≤ A∧∀i:I,CollarExtension K S g (m i) A:=by
  classical
  choose V hVo hVi hVV using hLocal
  let E:Set I:={i|∃A:ℝ,CollarExtension K S g (m i) A}
  have hEo:IsOpen E:=by
    apply isOpen_iff_mem_nhds.2
    intro i hi
    obtain ⟨A,hA⟩:=hi
    exact Filter.mem_of_superset ((hVo i).mem_nhds (hVi i)) (fun j hj=>⟨A*2,collarExtension_comp hA (hVV i j hj)⟩)
  have hEc:IsClosed E:=by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.2
    intro i hi
    apply Filter.mem_of_superset ((hVo i).mem_nhds (hVi i))
    intro j hj hjE
    obtain ⟨A,hA⟩:=hjE
    obtain ⟨B,hB⟩:=collarExtension_some_inverse (hVV i j hj)
    exact hi ⟨A*B,collarExtension_comp hA hB⟩
  have hAll:E=univ:=IsClopen.eq_univ ⟨hEc,hEo⟩ ⟨i₀,A₀,hSeed⟩
  have hEx(i:I):∃A:ℝ,CollarExtension K S g (m i) A:=by
    have hi:i∈E:=by rw [hAll];exact mem_univ _
    exact hi
  choose A hA using hEx
  have hA1(i:I):1 ≤ A i:=by
    obtain ⟨_,b,_,hb,_,_⟩:=hA i
    exact b.one_le_K.trans hb
  have hCover:(univ:Set I)⊆⋃i:I,V i:=fun i _=>mem_iUnion.2 ⟨i,hVi i⟩
  obtain ⟨J,hJ⟩:=isCompact_univ.elim_finite_subcover V hVo hCover
  let B:=1+∑i∈J,2*A i
  have hBn:1 ≤ B:=by
    dsimp [B]
    have hPos:0 ≤ ∑i∈J,2*A i:=Finset.sum_nonneg fun i _=>by linarith[hA1 i]
    linarith
  refine ⟨B,hBn,?_⟩
  intro i
  rcases mem_iUnion.1 (hJ (mem_univ i)) with ⟨j,hj⟩
  rcases mem_iUnion.1 hj with ⟨hjJ,hji⟩
  apply collarExtension_mono (collarExtension_comp (hA j) (hVV j i hji))
  have hSum:2*A j ≤ ∑k∈J,2*A k:=
    Finset.single_le_sum (f:=fun k=>2*A k) (fun k _=>by linarith[hA1 k]) hjJ
  dsimp [B]
  nlinarith

/-- Locally C¹-close true analytic annular parametrizations meet
the local-equivalence hypothesis by the actual ambient construction. -/
theorem actual_uniform_analytic_collar_family {I:Type*}
    [TopologicalSpace I][CompactSpace I][ConnectedSpace I]
    {U₀ V₀ K₀ S:Set ℂ}
    (hU₀:IsOpen U₀)(hV₀:IsOpen V₀)(hV₀b:Bornology.IsBounded V₀)
    (hVU:closure V₀⊆U₀)(hK₀:IsCompact K₀)(hKV:K₀⊆V₀)
    {g:ℂ→ℂ}{m:I→ℂ→ℂ}
    (hm:∀i,DifferentiableOn ℂ (m i) U₀)(hi:∀i,InjOn (m i) U₀)
    (hMap:∀i,MapsTo (m i) (closure V₀) S)
    (hCont:∀i:I,∀ ε>0,∃N:Set I,IsOpen N∧i∈N∧∀j∈N,∀w∈closure V₀,
      ‖m j w-m i w‖ ≤ ε∧‖deriv (m j) w-deriv (m i) w‖ ≤ ε)
    (i₀:I)(A₀:ℝ)(hSeed:CollarExtension K₀ S g (m i₀) A₀):
    ∃A:ℝ,1 ≤ A∧∀i:I,CollarExtension K₀ S g (m i) A:=by
  apply actual_uniform_collar_extensions i₀ A₀ hSeed
  intro i
  obtain ⟨ε,hε,hPatch⟩:=actual_local_analytic_collar_correction
    hU₀ hV₀ hV₀b hVU hK₀ hKV (hm i) (hi i) (hMap i)
  obtain ⟨N,hNo,hNi,hN⟩:=hCont i ε hε
  exact ⟨N,hNo,hNi,fun j hj=>hPatch (m j) (hm j) (hN j hj)⟩

end GeneralMultibrot.ActualAKLSCompactCollarTubing
