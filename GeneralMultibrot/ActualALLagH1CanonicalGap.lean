/- Actual S6 literal class → chosen canonical wide rectangle,
true canonical orientation for the original source piece, and
the SAME selected concrete H1 star reference. This is the
precise input to the prescribed metric registry on the original
analytic atlas. Original fine names are swapped exactly when
the literal path is reversed. Source-only awaiting validation. -/
module
public import GeneralMultibrot.ActualALLagH1ReferenceProvider
public import GeneralMultibrot.ActualALLagH1PrescribedWideReference

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarPathClassification
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualPaddedSideMarks
open GeneralMultibrot.CanonicalActualALRealizationStep GeneralMultibrot.CanonicalCoreArea
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2600000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (R:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (C₀:CoarseMarkAtlas A M R)(C₁:ArbitraryTimeFineMarkAtlas A M R 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (Z:LagH1EndAtlas A M R U C₀ C₁ L₀ L₁)
    (C:LagChosenModelCutCells A M)

local notation "p"=>towerPeriod 1 T'.relative (i+1)
local notation "P₀"=>M.marked.B.S.P
local notation "h₀"=>M.marked.B.S.h
local notation "H₀"=>M.marked.B.S.S
local notation "l₀"=>paddedLo (b:=b) (optionMarkNum C₀.num) (optionMarkList C₀.r)
local notation "u₀"=>paddedHi (b:=b) (optionMarkNum C₀.num) (optionMarkList C₀.r)
local notation "B₀"=>A.time.A 0
local notation "J₀"=>A.support.J
local notation "K₀"=>relativeCoarsePhysical A M

variable {m:ℕ}(a:Fin m→Arc (M.marked.B.S.P) (M.marked.B.S.h))(Mrect:∀k,FullMarkedFlower (M.marked.B.S.S) (a k))

structure LagCanonicalGap (t:ℕ)(D:RelativeFineTimeData A M t)
    (q:Quotient (actualSideSetoid P₀ h₀ b))(γ:C(I,ℂ))(i₀ i₁:Fin D.P.m) where
  src:SideDatum P₀ h₀ b
  key:Quotient.mk (actualSideSetoid P₀ h₀ b) src=q
  Ref:LagH1SourceReference A M R U C₀ C₁ L₀ L₁ Z C src
  k:Fin m
  wide:5<(Mrect k).M.R.W
  wholeRel:src.arc.Rel (M.marked.B.S.S).pos (a k)
  rev:Bool
  near:Fin p
  far:Fin p
  e_eq:(a k).e=some near
  f_eq:(a k).f=some far
  near_eq:near=(if rev then Ref.D.arc.f else Ref.D.arc.e)
  far_eq:far=(if rev then Ref.D.arc.e else Ref.D.arc.f)
  low:Fin D.P.m
  high:Fin D.P.m
  low_eq:low=(if rev then i₁ else i₀)
  high_eq:high=(if rev then i₀ else i₁)
  γ0:actualALOrientPath rev γ 0∈actualSewnFineHole A M t D low
  γ1:actualALOrientPath rev γ 1∈actualSewnFineHole A M t D high
  α:ProperIdealPath (h₀ (a k).e) 0 (h₀ (a k).e) univ (a k).J
  ζ:ProperIdealPath (h₀ (a k).e) 0 (h₀ (a k).e) univ (a k).J
  literal:∀r∈Ioo (0:I) 1,P₀ (a k).e (α.path r)=D.R.G (actualALOrientPath rev γ r)
  refTrace:∀r∈Ioo (0:I) 1,P₀ (a k).e (ζ.path r)=actualALOrientPath rev Ref.ξs r

theorem actual_AL_lag_H1_canonical_gap
    {F:Finset (IntrinsicClass P₀ h₀ b)}
    (HP:∀Dsrc:SideDatum P₀ h₀ b,Sum.inl (Quotient.mk _ Dsrc)∈F→
      Nonempty (LagH1SourceReference A M R U C₀ C₁ L₀ L₁ Z C Dsrc))
    (hWide:∀x∈F,x∈ActualGlobalIntrinsicWide l₀ u₀)
    (hComplete:∀a':Arc P₀ h₀,2<a'.wid→∃k,a'.Rel (M.marked.B.S.S).pos (a k))
    (t:ℕ)(D:RelativeFineTimeData A M t)(γ:C(I,ℂ))(hγ:∀r,γ r∈(A.time.A t).D)
    (i₀ i₁:Fin D.P.m)(hi₀:γ 0∈actualSewnFineHole A M t D i₀)
    (hi₁:γ 1∈actualSewnFineHole A M t D i₁)
    (q:Quotient (actualSideSetoid P₀ h₀ b))(hq:Sum.inl q∈F)
    (hRep:actualIntrinsicPathRep l₀ u₀ (Sum.inl q)
      (actualReturnPath (A.time.A t) B₀ D.R γ hγ)):
    Nonempty (LagCanonicalGap A M R U C₀ C₁ L₀ L₁ Z C a Mrect t D q γ i₀ i₁):=by
  let δ:=actualReturnPath (A.time.A t) B₀ D.R γ hγ
  obtain ⟨Dsrc,hDsrc,α,_,hα,_,_,_⟩:=actual_AL_intrinsic_literal_finite_upper H₀ l₀ u₀ q δ hRep
  have hF:Sum.inl (Quotient.mk (actualSideSetoid P₀ h₀ b) Dsrc)∈F:=hDsrc.symm ▸ hq
  obtain ⟨Ref⟩:=HP Dsrc hF
  obtain ⟨k,hk,hRel⟩:=actual_AL_intrinsic_wide_canonical_dispatch H₀ l₀ u₀ a Mrect hComplete Dsrc (hWide _ hF)
  obtain ⟨rev,α',ζ',he,hf,hα',hζ'⟩:=actual_AL_canonical_pair_orientation_ends H₀ hRel α Ref.ζs δ Ref.ξs
    hα (fun r hr=>(Ref.trace r hr).2)
  have hE:Dsrc.arc.e=some Ref.D.arc.e:=congrArg (fun a=>a.arc.e) Ref.src.symm
  have hF':Dsrc.arc.f=some Ref.D.arc.f:=congrArg (fun a=>a.arc.f) Ref.src.symm
  let e:Fin p:=if rev then Ref.D.arc.f else Ref.D.arc.e
  let f:Fin p:=if rev then Ref.D.arc.e else Ref.D.arc.f
  let l:Fin D.P.m:=if rev then i₁ else i₀
  let u:Fin D.P.m:=if rev then i₀ else i₁
  have hE':(a k).e=some e:=by rw [he,hE,hF'];cases rev <;> rfl
  have hF'':(a k).f=some f:=by rw [hf,hE,hF'];cases rev <;> rfl
  have hL:actualALOrientPath rev γ 0∈actualSewnFineHole A M t D l:=by
    cases rev
    · exact hi₀
    · simpa [l,actualALOrientPath,actualALOrientTime] using hi₁
  have hU:actualALOrientPath rev γ 1∈actualSewnFineHole A M t D u:=by
    cases rev
    · exact hi₁
    · simpa [u,actualALOrientPath,actualALOrientTime] using hi₀
  exact ⟨⟨Dsrc,hDsrc,Ref,k,hk,hRel,rev,e,f,hE',hF'',rfl,rfl,l,u,rfl,rfl,hL,hU,
    α',ζ',hα',hζ'⟩⟩

/-- Actual whole analytic width equality of the selected original
intrinsic H1 class and the very same canonical measured rectangle. -/
theorem LagCanonicalGap.wholeWidth
    {t:ℕ}{D:RelativeFineTimeData A M t}{q:Quotient (actualSideSetoid P₀ h₀ b)}
    {γ:C(I,ℂ)}{i₀ i₁:Fin D.P.m}
    (P:LagCanonicalGap A M R U C₀ C₁ L₀ L₁ Z C a Mrect t D q γ i₀ i₁):
    P.src.arc.wid=(a P.k).wid:=Arc.Rel.wid H₀ GeneralMultibrot.CanonicalQuadIntegral.quadMap P.wholeRel

/-- The selected canonical reference still lies in the SAME actual
model star, has the SAME physical projection relation, and its
ends are the exact oriented coarse compact labels. -/
theorem LagCanonicalGap.oriented_reference_geometry
    {t:ℕ}{D:RelativeFineTimeData A M t}{q:Quotient (actualSideSetoid P₀ h₀ b)}
    {γ:C(I,ℂ)}{i₀ i₁:Fin D.P.m}
    (P:LagCanonicalGap A M R U C₀ C₁ L₀ L₁ Z C a Mrect t D q γ i₀ i₁):
    let ξm:=actualALOrientPath P.rev P.Ref.ξm
    let ξs:=actualALOrientPath P.rev P.Ref.ξs
    (∀r,ξs r∈(A.time.A 0).D)∧(∀r,ξs r=Z.D₀.emb ((A.support.J).symm (ξm r)))∧
    (∀r∈Ioo (0:I) 1,ξm r∈actualStarDisk (M.Z i).cell C P.Ref.x)∧
    ξs 0∈(A.time.A 0).H '' K₀ P.near∧ξs 1∈(A.time.A 0).H '' K₀ P.far:=by
  intro ξm ξs
  refine ⟨fun r=>(P.Ref.geom (actualALOrientTime P.rev r)).2.2.2.1,?_,?_,?_,?_⟩
  · intro r
    have h:=P.Ref.geom (actualALOrientTime P.rev r)
    change P.Ref.ξs _=Z.D₀.emb ((A.support.J).symm (P.Ref.ξm _))
    rw [h.2.2.1,h.1]
  · intro r hr
    exact P.Ref.star _ (actual_AL_orient_time_interior P.rev hr)
  · rw [P.near_eq]
    cases he:P.rev
    · simpa [ξs,he,actualALOrientPath,actualALOrientTime] using P.Ref.source0
    · simpa [ξs,he,actualALOrientPath,actualALOrientTime] using P.Ref.source1
  · rw [P.far_eq]
    cases he:P.rev
    · simpa [ξs,he,actualALOrientPath,actualALOrientTime] using P.Ref.source1
    · simpa [ξs,he,actualALOrientPath,actualALOrientTime] using P.Ref.source0

end GeneralMultibrot.ActualALMeasuredSelection
