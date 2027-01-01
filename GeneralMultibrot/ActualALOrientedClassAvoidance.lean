/- Actual one-step AL6.3 on the oriented finite class system.
Both lower-upper classes and essential lower-lower classes are
spliced using their LITERAL marked endpoints. The resulting
proper representative need not already land physically; that
is handled by accessible geodesic re-picking, with the same
marked pair. No assertion that an arbitrary proper physical
curve extends to its compact hole is needed.
Reconstructed source pending fresh kernel validation. -/
module
public import GeneralMultibrot.ActualALStageFixedEndSplice
public import GeneralMultibrot.ActualALWideOrientedPairs
public import GeneralMultibrot.CanonicalActualReverseProperEnd
public import GeneralMultibrot.CanonicalActualIntrinsicEndIndices

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualALStageFineSetup
open GeneralMultibrot.ActualALStageRegistry GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.ActualALPhysicalInvariantTransport GeneralMultibrot.ActualALAllContactSplice
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualPaddedSideMarks
open GeneralMultibrot.CanonicalActualIntrinsicEndIndices GeneralMultibrot.CanonicalActualALClassType
open GeneralMultibrot.CanonicalActualIntrinsicWideRealization GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualDynamicalBoettcher
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 5000000

def actualIntrinsicProperAvoiding {ι:Type*}{P:ι→ℂ→ℂ}{h:ι→ℝ}{b:ℕ}
    (l u:ι→Fin b→ℝ)(x:IntrinsicClass P h b)(D:Set ℂ):Prop:=
  match x with
  | Sum.inl q=>∃E:SideDatum P h b,Quotient.mk (actualSideSetoid P h b) E=q∧
      ∃δ:ProperIdealPath (h E.arc.e) 0 (h E.arc.e) univ univ,
        (δ.path 0).re∈Ioo (l E.arc.e E.left+E.lx) (u E.arc.e E.left+E.lx)∧
        (∀t∈Ioo (0:I) 1,P E.arc.e (δ.path t)∈D)∧
        ∃y∈Ioo (l E.arc.f E.right+E.rx) (u E.arc.f E.right+E.rx),
        Tendsto E.arc.T (𝓝[S (h E.arc.e)] (δ.path 1)) (𝓝[S (h E.arc.f)] (y:ℂ))
  | Sum.inr E=>∃n:ℤ,∃δ:ProperIdealPath (h E.endId) 0 0 univ univ,
      (δ.path 0).re∈Ioo (l E.endId E.left+n) (u E.endId E.left+n)∧
      (δ.path 1).re∈Ioo (l E.endId E.right+(n+E.turn:ℤ)) (u E.endId E.right+(n+E.turn:ℤ))∧
      ∀t∈Ioo (0:I) 1,P E.endId (δ.path t)∈D

theorem actual_real_ray_marks_eq_of_heq {d:ℕ}(hd:2≤d){c:ℂ}
    {M M':Set ℂ}{θ θ' P:ℂ→ℂ}{k:ℝ}
    {R:ReflectedOrdinaryEnd θ P k}{R':ReflectedOrdinaryEnd θ' P k}
    (hM:M=M')(hθ:θ=θ')(hR:HEq R R'):
    actualRealRayMarks hd c M R=actualRealRayMarks hd c M' R':=by
  subst M'
  subst θ'
  cases eq_of_heq hR
  rfl

variable {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{L:LittleReturn d c (p*q)}{a:ℂ}{i₀:Fin p}
variable {St:StageStep hd c H L a i₀}
variable {A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St)}
variable {B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L)} {η:ℝ→ℂ}

theorem actual_AL_one_oriented_class_avoidance (hc:c∈multibrotSet d)
    (V:StageAvoidanceGeometry St A B η)(G:StagePhysicalRegistry St A B)
    {bs bt:ℕ}(hBound:∀i,G.num i≤bs)(hNum:∀i,0<G.num i)(hTwo:∀j,2≤G.targetNum j)
    (F:Finset (IntrinsicClass (fun j=>B.P (some j)) (fun j=>B.h (some j)) bt))
    (hRefs:∀x∈F,∃δ:C(I,ℂ),actualIntrinsicPathRep (paddedLo G.targetNum G.targetR) (paddedHi G.targetNum G.targetR) x δ∧
      δ 0∉stageCoarseCusps St∧δ 1∉stageCoarseCusps St∧
      ∀t∈Ioo (0:I) 1,δ t∉(criticalIter d c) '' (η '' Icc 0 1))
    {x:IntrinsicClass (fun j=>B.P (some j)) (fun j=>B.h (some j)) bt}
    (hEss:EssentialMarkedPair G.targetNum G.targetR x)
    (hReal:PhysicalALRealizes
      (P:=fun j=>B.P (some j)) (h:=fun j=>B.h (some j))
      (Q:=fun i=>A.P (some i)) (k:=fun i=>A.h (some i)) (b:=bt) (b':=bs)
      (paddedLo G.targetNum G.targetR) (paddedHi G.targetNum G.targetR)
      (paddedLo G.num G.r) (paddedHi G.num G.r)
      (U:={z|greenPotential d c z<H/(d:ℝ)}) (F:=criticalIter d c)
      (show ContinuousOn (criticalIter d c) _ from by unfold criticalIter;fun_prop)
      (stagePeriodic L) (stageFine St) (stageFineCusps St) x (F:Set _)):
    actualIntrinsicProperAvoiding (paddedLo G.targetNum G.targetR) (paddedHi G.targetNum G.targetR)
      x (stageAvoid L H η):=by
  obtain ⟨γ,hγ,hγ0,hγ1,hOut,hNo,hRep,_,hRealizes⟩:=hReal
  cases x with
  | inl X=>
    obtain ⟨E,hE,α,hα0,hPhys,y,hy,hFar⟩:=hRep
    let j:=E.arc.e
    let j':=E.arc.f
    have h0K:=actual_literal_gap_start_mem (St.oldCompact j) (G.HT.af j) α γ hPhys
    have h1K:=actual_literal_gap_finish_mem (St.oldCompact j') (G.HT.af j') α γ E.arc.T
      (fun t ht=>(E.arc.L.c _ (α.interior t ht)).trans (hPhys t ht)) hFar
    obtain ⟨E₀,hK0,hM0,hθ0,hRC0,hlo0,hhi0⟩:=V.marked_host G hTwo hα0
    obtain ⟨E₁,hK1,hM1,hθ1,hRC1,hlo1,hhi1⟩:=V.marked_host G hTwo hy
    obtain ⟨r,hrc,hra,_,hInv,hForward⟩:=actual_far_boundary_both G.HT E.arc
    obtain ⟨β,hβ0,hβ,_⟩:=actual_reverse_nontrivial_proper G.HT E.arc α
      (hFar.comp (actual_AL_terminal_strip_limit α))
    let J:=Ioo E₀.lo E₀.hi
    let K:=r '' Ioo E₁.lo E₁.hi
    have hJ:Convex ℝ J:=convex_Ioo _ _
    have hK:Convex ℝ K:=(isPreconnected_Ioo.image r hrc.continuousOn).convex
    have hNear:(α.path 0).re∈J:=by simpa [J,hlo0,hhi0] using hα0
    have hy':y∈Ioo E₁.lo E₁.hi:=by simpa [hlo1,hhi1] using hy
    have hEnd:=actual_proper_far_coordinate_eq hInv α hFar
    have hFin:(α.path 1).re∈K:=⟨y,hy',by simpa using (congrArg Complex.re hEnd).symm⟩
    let α':ProperIdealPath (B.h (some j)) 0 (B.h (some j)) J K:=
      ⟨α.path,α.interior,⟨hNear,α.start.2⟩,⟨hFin,α.finish.2⟩⟩
    have hβNear:(β.path 0).re∈Ioo E₁.lo E₁.hi:=by simpa [hβ0] using hy'
    have hFarSet:∀v∈Ioo E₁.lo E₁.hi,∃z:ℂ,z.re∈K∧z.im=B.h (some j)∧
        Tendsto E.arc.T' (𝓝[S (B.h (some j'))] (v:ℂ)) (𝓝 z):=by
      intro v hv
      refine ⟨(r v:ℂ)+B.h (some j)*Complex.I,?_,by simp, (hInv v).mono_right nhdsWithin_le_nhds⟩
      have hv':r v∈K:=mem_image_of_mem r hv
      simpa using hv'
    have hPos:0<B.h (some j):=G.HT.pos j
    have hNever : B.h (some j)≠0:=hPos.ne'
    obtain ⟨δ,hδ⟩:=actual_AL_stage_fixed_end_splice hc V G hBound hNum F hRefs E₀ E₁ hK0
      E.arc.L hJ hK α' β (fun t ht=>(hβ t ht).symm) hNear hβNear subset_rfl hFarSet γ hγ hPhys
      (hK0.symm ▸ h0K) (hK1.symm ▸ h1K) hOut hNo
      (fun h=>False.elim (hNever h)) (fun h=>False.elim (hNever h)) (fun h=>False.elim (hNever h)) hRealizes
    let δ':ProperIdealPath (B.h (some j)) 0 (B.h (some j)) univ univ:=
      ⟨δ.path,δ.interior,⟨mem_univ _,δ.start.2⟩,⟨mem_univ _,δ.finish.2⟩⟩
    obtain ⟨v,hv,he⟩:=δ.finish.1
    refine ⟨E,hE,δ',?_,hδ,v,?_,?_⟩
    · simpa [δ',J,hlo0,hhi0] using δ.start.1
    · simpa [hlo1,hhi1] using hv
    · have he':δ'.path 1=(r v:ℂ)+B.h (some j)*Complex.I:=by
        apply Complex.ext
        · simpa using he.symm
        · simpa using δ.finish.2
      rw [he']
      exact hForward v
  | inr E=>
    obtain ⟨n,α,hα0,hα1,hPhys⟩:=hRep
    let j:=E.endId
    have h0K:=actual_literal_gap_start_mem (St.oldCompact j) (G.HT.af j) α γ hPhys
    have h1K:=actual_literal_peripheral_gap_finish_mem (St.oldCompact j) (G.HT.af j) α γ hPhys
    obtain ⟨E₀,hK0,hM0,hθ0,hRC0,hlo0,hhi0⟩:=V.marked_host G hTwo hα0
    obtain ⟨E₁,hK1,hM1,hθ1,hRC1,hlo1,hhi1⟩:=V.marked_host G hTwo hα1
    let J:=Ioo E₀.lo E₀.hi
    let K:=Ioo E₁.lo E₁.hi
    have hNear:(α.path 0).re∈J:=by simpa [J,hlo0,hhi0] using hα0
    have hFin:(α.path 1).re∈K:=by simpa [K,hlo1,hhi1] using hα1
    let α':ProperIdealPath (B.h (some j)) 0 0 J K:=
      ⟨α.path,α.interior,⟨hNear,α.start.2⟩,⟨hFin,α.finish.2⟩⟩
    let β:ProperIdealPath (B.h (some j)) 0 0 univ univ:=
      ⟨⟨α.path∘unitInterval.symm,α.path.continuous.comp unitInterval.continuous_symm⟩,
      fun t ht=>α.interior _ (by change 0<1-(t:ℝ)∧1-(t:ℝ)<1;exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩),
      ⟨mem_univ _,by simpa using α.finish.2⟩,⟨mem_univ _,by simpa using α.start.2⟩⟩
    have hβNear:(β.path 0).re∈Ioo E₁.lo E₁.hi:=by simpa [β,Function.comp_def,K] using hFin
    have hβ:∀t∈Ioo (0:I) 1,id (α'.path t)=β.path (unitInterval.symm t):=by
      intro t ht
      simp [α',β,Function.comp_def,unitInterval.symm_symm]
    have hSame:actualRealRayMarks hd c E₁.E.M E₁.E.RC=actualRealRayMarks hd c E₀.E.M E₀.E.RC:=
      (actual_real_ray_marks_eq_of_heq hd hM1 hθ1 hRC1).trans
        (actual_real_ray_marks_eq_of_heq hd hM0 hθ0 hRC0).symm
    have hSep:paddedHi G.targetNum G.targetR j E.left<paddedLo G.targetNum G.targetR j E.right+E.turn∨
      paddedHi G.targetNum G.targetR j E.right+E.turn<paddedLo G.targetNum G.targetR j E.left:=hEss
    have hEss':¬((E₀.lo=E₁.lo∧E₀.hi=E₁.hi)∨E₀.hi=E₁.lo∨E₁.hi=E₀.lo):=by
      rw [hlo0,hhi0,hlo1,hhi1]
      push_cast
      rintro (⟨h1,h2⟩|h|h)
      · rcases hSep with hs|hs <;> linarith [hα0.1,hα0.2]
      · rcases hSep with hs|hs <;> linarith [hα0.1,hα0.2,hα1.1,hα1.2]
      · rcases hSep with hs|hs <;> linarith [hα0.1,hα0.2,hα1.1,hα1.2]
    have hFarSet:∀v∈Ioo E₁.lo E₁.hi,∃z:ℂ,z.re∈K∧z.im=(0:ℝ)∧
        Tendsto id (𝓝[S (B.h (some j))] (v:ℂ)) (𝓝 z):=by
      intro v hv
      exact ⟨(v:ℂ),by simpa [K] using hv,by simp,tendsto_id.mono_right nhdsWithin_le_nhds⟩
    obtain ⟨δ,hδ⟩:=actual_AL_stage_fixed_end_splice hc V G hBound hNum F hRefs E₀ E₁ hK0
      (identityEndLift (B.P (some j)) (B.h (some j))) (convex_Ioo _ _) (convex_Ioo _ _) α' β hβ hNear hβNear
      subset_rfl hFarSet γ hγ hPhys (hK0.symm ▸ h0K) (hK1.symm ▸ h1K) hOut hNo
      (fun _=>hSame) (fun _=>rfl) (fun _=>hEss') hRealizes
    let δ':ProperIdealPath (B.h (some j)) 0 0 univ univ:=
      ⟨δ.path,δ.interior,⟨mem_univ _,δ.start.2⟩,⟨mem_univ _,δ.finish.2⟩⟩
    refine ⟨n,δ',?_,?_,hδ⟩
    · simpa [δ',J,hlo0,hhi0] using δ.start.1
    · simpa [δ',K,hlo1,hhi1] using δ.finish.1

end GeneralMultibrot.ActualALMeasuredSelection
