/- Assembly of the actual initial center--physical marked complement
homeomorphism and its adjacent corrected-map lift from the literal
linked path in a true compact phase host. Every phase-index mark is
preserved by construction. Reconstructed draft; kernel check pending. -/
module
public import GeneralMultibrot.ActualPrimitiveLinkedMotionBuild
public import GeneralMultibrot.ActualPrimitiveShiftedPunctureHomotopy
public import GeneralMultibrot.ActualPrimitiveOneStepMarkAssembly
public import GeneralMultibrot.ActualPrimitiveSmallCorrectionHomotopy
public import GeneralMultibrot.ActualPrimitiveBoundedMarkTower
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric
open Function hiding extend
open scoped Classical
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualPrimitiveLinkedRootChain
open GeneralMultibrot.ActualPrimitiveLinkedMotionBuild
open GeneralMultibrot.ActualPrimitiveRelativeFiniteCollapse GeneralMultibrot.ActualPrimitiveRelativePunctureExtrusion
open GeneralMultibrot.ActualPrimitiveMarkedRootStage GeneralMultibrot.ActualPrimitiveMarkedHomotopyCalculus
open GeneralMultibrot.ActualPrimitiveCoherentRootStep
open GeneralMultibrot.ActualPrimitiveShiftedPunctureHomotopy GeneralMultibrot.ActualPrimitiveOneStepMarkAssembly
open GeneralMultibrot.ActualPrimitiveSmallCorrectionHomotopy GeneralMultibrot.ActualPrimitiveMarkedCollapse
open GeneralMultibrot.ActualPrimitiveBoundedMarkTower GeneralMultibrot.ActualPrimitivePuncturedPlaneEnds
namespace GeneralMultibrot.ActualPrimitiveLinkedBaseAssembly
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 5400000

theorem actual_family_puncture {d p:ℕ}{c:ℂ}{U K:Fin p→Set ℂ}(A:Family U K)
    (hMarks:∀i:Fin p,A.mark i=criticalOrbit d c i.val):A.punct=oldMarks d p c:=by
  ext z
  constructor
  · intro hz i hi he
    exact hz ⟨⟨i,hi⟩,(hMarks ⟨i,hi⟩).trans he.symm⟩
  · intro hz
    rintro ⟨i,hi⟩
    exact hz i.val i.isLt (hi.symm.trans (hMarks i))

theorem actual_family_map_homotopy {p:ℕ}{U K:Fin p→Set ℂ}(A:Family U K):
    Htp A.coreᶜ A.punct id A.map:=by
  let Ω:=Icc (0:ℝ) 1×ˢA.coreᶜ
  let H:ℝ × ℂ→ℂ:=fun q=>if h:q∈Ω then A.hom ⟨q.1,h.1⟩ ⟨q.2,h.2⟩ else 0
  have hH:ContinuousOn H Ω:=by
    apply continuousOn_iff_continuous_restrict.2
    let j:Ω→↥(Icc (0:ℝ) 1)×↥A.coreᶜ:=fun q=>(⟨q.val.1,q.2.1⟩,⟨q.val.2,q.2.2⟩)
    have hj:Continuous j:=((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    exact (A.hom_continuous.comp hj).congr (fun q=>by dsimp[H,j];rw[dif_pos q.2])
  refine ⟨H,hH,?_,?_,?_⟩
  · intro z hz
    rw[show H (0,z)=A.hom ⟨0,by simp⟩ ⟨z,hz⟩ from dif_pos (show ((0:ℝ),z)∈Ω from ⟨by simp,hz⟩)]
    exact A.hom_zero _
  · intro z hz
    rw[show H (1,z)=A.hom ⟨1,by simp⟩ ⟨z,hz⟩ from dif_pos (show ((1:ℝ),z)∈Ω from ⟨by simp,hz⟩)]
    exact A.hom_one _
  · intro q hq
    rw[show H q=A.hom ⟨q.1,hq.1⟩ ⟨q.2,hq.2⟩ from dif_pos hq]
    exact A.hom_avoids _ _

/-- Base marked relative comparison. The two input compact families are
genuine (disjoint) physical phase cycles, and the linked path must
already lie in the target critical host. -/
theorem actual_linked_base_comparison {d p:ℕ}(hd:0<d)(hp:0<p){a c:ℂ}
    (ha:criticalOrbit d a p=0){U V D K:Fin p→Set ℂ}
    (A:Family U D)(B:Family V K)
    (hA:∀i:Fin p,A.mark i=criticalOrbit d a i.val)
    (hB:∀i:Fin p,B.mark i=criticalOrbit d c i.val)
    (hRet:criticalOrbit d c p∈K ⟨0,hp⟩)
    (hL:Linked d p c (V ⟨0,hp⟩) a)
    (φ:ℂ≃ₜℂ)(hEqv:∀ζ z:ℂ,ζ^d=1→φ (ζ*z)=ζ*φ z)
    (hφSymm:Htp B.punct B.punct id φ.symm)
    (hPN:(criticalIter d a)⁻¹'A.coreᶜ⊆A.coreᶜ)
    (hGN:(criticalIter d c∘φ)⁻¹'B.coreᶜ⊆B.coreᶜ):
    let P:=criticalIter d a
    let G:=criticalIter d c∘φ
    ∃H:↥A.coreᶜ≃ₜ↥B.coreᶜ,∃J:↥(P⁻¹'A.coreᶜ)≃ₜ↥(G⁻¹'B.coreᶜ),
      (∀z∈P⁻¹'A.coreᶜ,G (extend J z)=extend H (P z))∧
      DeckMap d (P⁻¹'A.coreᶜ) (extend J)∧
      Htp (P⁻¹'A.coreᶜ) B.coreᶜ (extend J) (extend H)∧
      BoundedOn (extend H) A.coreᶜ∧BoundedOn (extend H.symm) B.coreᶜ∧
      (∀i:Fin p,EndTo (D i) (K i) (extend H)):=by
  let i₀:Fin p:=⟨0,hp⟩
  let F:=B.D i₀
  have hF0:F.β 0=0:=by simpa[F,i₀,Family.mark,GeneralMultibrot.ActualPrimitiveLocalCollapse.Data.x] using hB i₀
  let v:=F.β.symm (criticalOrbit d c p)
  have hv:‖v‖<1:=by
    have h:=F.sub hRet
    rw[F.disk] at h
    obtain ⟨w,hw,he⟩:=h
    dsimp[v];rw[←he,F.β.symm_apply_apply]
    exact mem_ball_zero_iff.1 hw
  let γ:C(unitInterval,ℂ):=⟨fun t=>F.β ((t:ℝ) • v),F.β.continuous.comp (continuous_subtype_val.smul continuous_const)⟩
  have hγV:range γ⊆V i₀:=by
    rintro _ ⟨t,rfl⟩
    rw[F.disk]
    refine ⟨(t:ℝ) • v,mem_ball_zero_iff.2 ?_,rfl⟩
    rw[norm_smul,Real.norm_eq_abs,abs_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt hv
  have hAvoid (i : Fin p) (hi : 0 < i.val):criticalOrbit d c i.val∉V i₀:=by
    intro hm
    have he:i₀≠i:=fun h=>by
      have hEq:0=i.val:=congrArg Fin.val h
      omega
    exact disjoint_left.1 (B.host_disjoint he) hm ((hB i)▸(B.D i).sub (B.D i).root)
  obtain ⟨γ',hγ'V,hJoin⟩:=hL
  have hγ':(c,γ')∈MarkedPaths d p:=hJoin.target_mem
  have hL':Linked d p c (V i₀) a:=⟨γ',hγ'V,hJoin⟩
  have hγ:(c,γ)∈MarkedPaths d p:=by
    refine ⟨hγ'.1,?_,?_,?_⟩
    · change F.β ((0:ℝ) • v)=0
      rw[zero_smul,hF0]
    · change F.β ((1:ℝ) • v)=criticalOrbit d c p
      rw[one_smul,F.β.apply_symm_apply]
    · intro t i hi he
      exact hAvoid i hi (he▸hγV (mem_range_self t))
  let E:ℂ≃ₜ↥(V i₀):=Homeomorph.unitBall.trans ((F.β.image (ball 0 1)).trans (Homeomorph.setCongr F.disk.symm))
  obtain ⟨M,hΓ⟩:=actual_linked_motion hp hL' E hAvoid γ hγ hγV
  have hAOld:=actual_family_puncture A hA
  have hBOld:=actual_family_puncture B hB
  have hAcore:A.coreᶜ⊆oldMarks d p a:=hAOld▸A.core_compl_sub
  have hBcore:B.coreᶜ⊆oldMarks d p c:=hBOld▸B.core_compl_sub
  have hπ:=actual_family_map_homotopy A
  have hπ':Htp A.coreᶜ (oldMarks d p a) id A.map:=hAOld▸hπ
  have hσ:Htp (oldMarks d p c) (oldMarks d p c) id B.sigma:=hBOld▸B.actual_inverse_collapse_homotopy
  have h4:=actual_shifted_puncture_homotopy hp M B hB hRet (fun t ht=>hΓ t ht)
  obtain ⟨root,hr,hroot,hDeck,hHtp⟩:=actual_linked_root_chain hd hp ha M hPN hAcore hπ' hσ h4
  let θ:ℂ≃ₜℂ:=
    ⟨⟨fun z=>M.Θ ((0,0),z),fun z=>M.J ((0,0),z),M.left 0 0,M.right 0 0⟩,
     M.ΘCont.comp (continuous_const.prodMk continuous_id),
     M.JCont.comp (continuous_const.prodMk continuous_id)⟩
  have hθ:MapsTo θ A.punct B.punct:=by rw[hAOld,hBOld];exact M.at_zero_map hp
  have hθ' : MapsTo θ.symm B.punct A.punct := by
    rw[hAOld,hBOld]
    intro z hz
    apply M.inv_avoid (s := 0) (t := 0) (by simp) (by simp)
    · rw[M.γ0 _ (by simp)];simpa using hz 0 hp
    · intro i hi hip;simpa[M.cc0] using hz i hip
  have hθImg:θ ''A.punct=B.punct:=by
    apply subset_antisymm
    · rintro _ ⟨z,hz,rfl⟩;exact hθ hz
    · intro z hz;exact ⟨θ.symm z,hθ' hz,θ.apply_symm_apply z⟩
  let Θ:↥A.punct≃ₜ↥B.punct:=(θ.image A.punct).trans (Homeomorph.setCongr hθImg)
  let H:↥A.coreᶜ≃ₜ↥B.coreᶜ:=(A.E.trans Θ).trans B.E.symm
  have hH(z:ℂ)(hz:z∈A.coreᶜ):extend H z=B.sigma (θ (A.map z)):=by
    rw[extend_at H hz]
    have hAP:A.map z∈A.punct:=(A.E ⟨z,hz⟩).2
    rw[Family.sigma,extend_at _ (hθ hAP)]
    rfl
  have hEq(z:ℂ)(hz:z∈(criticalIter d a)⁻¹'A.coreᶜ):
      criticalIter d c (root z)=extend H (criticalIter d a z):=by
    rw[hH _ hz]
    exact hroot z hz
  have hPunct:Htp ((criticalIter d a)⁻¹'A.coreᶜ) B.punct root (extend H):=by
    apply htp_congr (hBOld.symm▸hHtp)
    · intro z hz;rfl
    · intro z hz;exact hH z (hPN hz)
  have hX:IsOpen A.coreᶜ:=(isClosed_iUnion_of_finite fun i=>(A.D i).compact.isClosed).isOpen_compl
  have hY:IsOpen B.coreᶜ:=(isClosed_iUnion_of_finite fun i=>(B.D i).compact.isClosed).isOpen_compl
  have ha':a∉A.coreᶜ:=by
    intro hm
    -- a is the first critical value, which is one of the actual
    -- phase marks (for p=1 it coincides with 0).
    by_cases he:p=1
    · have ha0:a=0:=by simpa[he,criticalOrbit_one_of_pos hd] using ha
      apply hm
      refine mem_iUnion.2 ⟨i₀,?_⟩
      have hMark:A.mark i₀∈D i₀:=(A.D i₀).root
      rw[hA i₀] at hMark
      simpa[i₀,ha0] using hMark
    · let i:Fin p:=⟨1,by omega⟩
      apply hm
      refine mem_iUnion.2 ⟨i,?_⟩
      have hMark:A.mark i∈D i:=(A.D i).root
      rw[hA i] at hMark
      simpa[i,criticalOrbit_one_of_pos hd] using hMark
  have hc':c∉B.coreᶜ:=by
    intro hm
    by_cases he:p=1
    · exact hm (mem_iUnion.2 ⟨i₀,by simpa[he,criticalOrbit_one_of_pos hd] using hRet⟩)
    · let i:Fin p:=⟨1,by omega⟩
      apply hm
      refine mem_iUnion.2 ⟨i,?_⟩
      have hMark:B.mark i∈K i:=(B.D i).root
      rw[hB i] at hMark
      simpa[i,criticalOrbit_one_of_pos hd] using hMark
  obtain ⟨J,hJ,hDJ,hHt⟩:=actual_one_step_mark_assembly hd B φ hEqv hX hY ha' hc' H hPN hGN hr hEq hDeck hPunct hφSymm
  have hBoundSigmaA:BoundedOn A.sigma A.punct:=by
    intro R
    obtain ⟨S,hS⟩:=actual_proper_reverse_bounded A.map_proper R
    exact ⟨S,fun z hz he=>hS _ (by rwa[A.map_sigma hz])⟩
  have hBoundSigmaB:BoundedOn B.sigma B.punct:=by
    intro R
    obtain ⟨S,hS⟩:=actual_proper_reverse_bounded B.map_proper R
    exact ⟨S,fun z hz he=>hS _ (by rwa[B.map_sigma hz])⟩
  have hMapA:MapsTo A.map A.coreᶜ A.punct:=fun z hz=>(A.E ⟨z,hz⟩).2
  have hMapB:MapsTo B.map B.coreᶜ B.punct:=fun z hz=>(B.E ⟨z,hz⟩).2
  have hBoundH:BoundedOn (extend H) A.coreᶜ:=by
    apply actual_bounded_congr (actual_bounded_comp (actual_bounded_comp
      (actual_continuous_bounded A.map A.map_continuous _) (actual_continuous_bounded θ θ.continuous _) hMapA)
      hBoundSigmaB (hθ.comp hMapA))
    intro z hz
    exact (hH z hz).symm
  have hBoundH':BoundedOn (extend H.symm) B.coreᶜ:=by
    apply actual_bounded_congr (actual_bounded_comp (actual_bounded_comp
      (actual_continuous_bounded B.map B.map_continuous _) (actual_continuous_bounded θ.symm θ.symm.continuous _) hMapB)
      hBoundSigmaA (hθ'.comp hMapB))
    intro z hz
    have hzB:B.map z∈B.punct:=hMapB hz
    change A.sigma (θ.symm (B.map z))=extend H.symm z
    rw[extend_at H.symm hz,Family.sigma,extend_at _ (hθ' hzB)]
    rfl
  refine ⟨H,J,hJ,hDJ,hHt,hBoundH,hBoundH',?_⟩
  -- Exact phase-i compact-end correspondence, using the literal
  -- physical collapse marks and inverse collapse neighborhood control.
  intro i O hO hKO
  obtain ⟨W,hW,hBW,hSigma⟩:=B.sigma_end i O hO hKO
  have hLabel:θ (A.mark i)=B.mark i:=by
    rw[hA,hB]
    by_cases he:i.val=0
    · simpa[θ,he,M.γ0 0 (by simp)] using M.zero 0 (by simp) 0 (by simp)
    · exact (M.marks 0 (by simp) 0 (by simp) i.val (Nat.pos_of_ne_zero he) i.isLt).trans
        (by rw[M.cc0])
  let W':Set ℂ:=A.map⁻¹'(θ⁻¹' W)
  let C:Set ℂ:=⋃j:{j:Fin p//j≠i},D j.val
  have hC:IsClosed C:=isClosed_iUnion_of_finite fun j=>(A.D j.val).compact.isClosed
  refine ⟨W'∩Cᶜ,(hW.preimage (θ.continuous.comp A.map_continuous)).inter hC.isOpen_compl,?_,?_⟩
  · intro z hz
    refine ⟨?_,?_⟩
    · have hzM:A.map z=A.mark i:=by rw[A.map_on i ((A.D i).sub hz),(A.D i).map_core _ hz];rfl
      change θ (A.map z)∈W
      rw[hzM,hLabel]
      exact hBW (mem_singleton _)
    · intro hm
      obtain ⟨j,hj⟩:=mem_iUnion.1 hm
      exact disjoint_left.1 (A.disjointCore j.property) hj hz
  · intro z hz
    have hzX:z∈A.coreᶜ:=by
      intro hm
      obtain ⟨j,hj⟩:=mem_iUnion.1 hm
      by_cases he:j=i
      · exact hz.2 (he▸hj)
      · exact hz.1.2 (mem_iUnion.2 ⟨⟨j,he⟩,hj⟩)
    rw[hH z hzX]
    apply hSigma
    refine ⟨hz.1.1,?_⟩
    have hP:θ (A.map z)∈B.punct:=hθ ((A.E ⟨z,hzX⟩).2)
    exact fun he=>hP ⟨i,(mem_singleton_iff.1 he).symm⟩

end GeneralMultibrot.ActualPrimitiveLinkedBaseAssembly
