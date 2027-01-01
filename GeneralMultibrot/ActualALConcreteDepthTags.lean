/-
Actual simultaneous all-label star tags at one tested depth.
Each retained noncorner literal class uses the one fixed
canonical dictionary entry, the genuine metric unit on its
original affine gap, and the true inverse model center.
No assumed scalar tag/visit assignment, and same-island
peripheral classes retain actual lower--lower paths.
Source-only until revalidation.
-/
module
public import GeneralMultibrot.ActualALFixedRegistryLiteralMetricRouteExactBeta
public import GeneralMultibrot.ActualALConcreteDepthClassAtlas
public import GeneralMultibrot.ActualALFixedRegistryLiteralMetricRoute
public import GeneralMultibrot.ActualALMeasuredH1GapDispatch
public import GeneralMultibrot.ActualALMeasuredOrientedLiteralIdentity
public import GeneralMultibrot.ActualALFixedCanonicalStarRegistry
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex unitInterval MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.ActualALWideSheetMiddleLines GeneralMultibrot.ActualALWideSheetEndCensus
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualALClassType GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualALWideSheetAtlas GeneralMultibrot.ActualALPhysicalCornerMass
open GeneralMultibrot.ActualALCoherentEscapeInitialData
open GeneralMultibrot.ActualALLiteralDepthMetricTests
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4100000
local notation "Ipar" => Ioo (0:ℝ) 1

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)(Z:CoarseMarkAtlas A M P)(B:ActualCoarseAtlas A M P Z)
    (U:RelativeFineTimeData A M 1)(C₁:ArbitraryTimeFineMarkAtlas A M P 1 U)
    (hp:3≤towerPeriod 1 T'.relative (i+1))
    {l m:ℕ}{a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h}
    (D:MeasuredCanonicalFamily M.marked.B.S.S a)
    (Mrect:∀k,FullMarkedFlower M.marked.B.S.S (a k))
    (time:ℕ)
local notation "p₀" => towerPeriod 1 T'.relative (i+1)
local notation "t" => time
local notation "P₀" => M.marked.B.S.P
local notation "h₀" => M.marked.B.S.h
local notation "B₀" => A.time.A 0
local notation "Bₛ" => A.time.A t
local notation "B_l" => A.time.A l
local notation "K_b" => relativeCoarsePhysical A M
variable [NeZero (towerPeriod 1 T'.relative (i+1))]
variable (ht:(time)≤l)
    (Q₁:HorizontalInitialData (A.time.A (time)) (A.time.A 0) (A.time.incAt 0 (time) (Nat.zero_le _))
      (relativeCoarsePhysical A M) (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q))
    (Q₂:HorizontalInitialData (A.time.A l) (A.time.A 0) (A.time.incAt 0 l (Nat.zero_le _))
      (relativeCoarsePhysical A M) (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q))
    (R:∀w:Fin (l+1),AllTimePieceReturn A M l w.val)
    (H1:MeasuredActualH1Family A M P Z B U C₁ hp D Q₂.Lift R)
    (S:RelativeFineTimeData A M (time))
local notation "Xf" => actualSewnFineDomain A M t S
local notation "Kf" => fun j:Fin S.P.m=>actualSewnFineHole A M t S j

variable (Good:Set (Fin m×ℝ))
    (Leaf:∀ell:Good,CompleteTimeGoodLeaf A M P Z B D Q₂.Lift R ell.val)
    (Wset:Finset (Fin m))(hw:∀k:Wset,5<(Mrect k.val).M.R.W)
    (hW:∀k:Fin m,5<(Mrect k).M.R.W→(a k).e≠none→(a k).f≠none→k∈Wset)
    (Bsheet:WideSheetFamily (X:=(actualSewnFineDomain A M (time) S)) (F:=S.R.G) (e:=d^(time)) a Mrect Wset)

variable (At:DepthClassAtlas A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet)
  (Mid:∀k:Wset,MiddleLines (Mrect k.val))
  (Ends:SheetEndLabels a Mrect Wset Bsheet Mid (fun j:Fin S.P.m=>actualSewnFineHole A M (time) S j) S.P.index)
local notation "Mod" => A.support.J∘(GeneralMultibrot.ActualFilledEndData.FilledEnd.Q Bₛ)
local notation "Corner" => cornerBadOriented (X:=Xf) (F:=S.R.G) a D Mrect Wset Q₁.Lift Good At.Reg0

/-- An optional tag is a genuine model inverse-star CENTER, not
a target class number. None retains the genuine source lower-
lower proper path, possibly winding. A nonempty tag retains
both exact physical endpoint labels (in the unreversed order)
and its very same local analytic metric index. -/
def actualDepthTagSpec (ell:Fin m×ℝ)(st:I×I)(z:Option ℂ):Prop:=
  match z with
  | none=>∃a:Fin S.P.m,At.γ ell st.1∈Kf a∧At.γ ell st.2∈Kf a∧
      ∃β:ProperIdealPath (S.S.h (some a)) 0 0 univ univ,
        ∀r∈Ioo (0:I) 1,(literalGap (At.γ ell) st) r=S.S.P (some a) (β.path r)
  | some z=>∃k:At.Used,∃l:Fin (d^t),
      z=Mod ((At.fixed k).z l)∧gapUnit Q₁.Lift (Bsheet.ρ k.val l) ell (realGap st)∧
      ∃i₀ i₁:Fin S.P.m,i₀≠i₁∧At.γ ell st.1∈Kf i₀∧At.γ ell st.2∈Kf i₁∧
        ((Ends.lo (k.val,l)=i₀∧Ends.hi (k.val,l)=i₁)∨
          (Ends.hi (k.val,l)=i₀∧Ends.lo (k.val,l)=i₁))∧
      ∃ψ:C(I,ℂ),ψ 0∈S.P.L i₀∧ψ 1∈S.P.L i₁∧
        ∀r∈Ioo (0:I) 1,ψ r∈connectedComponentIn
          (((criticalIter d A.support.a)^[t])⁻¹'ActualPhaseAStarPathClassification.actualStarDisk (M.Z i).cell H1.C (At.ref k).x) z

/-- Retain the actual chosen source class together with the
sheet/center used by the very same fixed metric route. This
field is constructed before any Ret or mass selection. -/
def actualDepthTagSourceLink (ell:Fin m×ℝ)(st:I×I)(z:Option ℂ):Prop:=
  match z with
  | none=>True
  | some z=>∃he:ell∈Good,
    ∃hs:st∈depthActualContacts A M P Z B D time ht Q₂ R S Good Leaf ⟨ell,he⟩,
    ∃k:At.Used,∃r:Fin (d^t),z=Mod ((At.fixed k).z r)∧
      concreteDepthCaseClass A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf
        ⟨⟨ell,he⟩,⟨st,hs⟩⟩ (At.Choice ⟨⟨ell,he⟩,⟨st,hs⟩⟩)=some k.val.val

/-- The chosen raw gap, canonical class, fixed metric sheet and
actual complete source reference beta are ONE joint witness.
In particular beta is not reselected after the measured Ret or
after the native positive split. Its reference path is exactly
the fixed class star path and its interior is the fixed sheet
anchor, rather than merely having the same periodic center. -/
def actualDepthTagJointRoute (ell:Fin m×ℝ)(st:I×I)(z:Option ℂ):Prop:=
  match z with
  | none=>True
  | some z=>∃he:ell∈Good,
    ∃hs:st∈depthActualContacts A M P Z B D time ht Q₂ R S Good Leaf ⟨ell,he⟩,
    let Ch:=At.Choice ⟨⟨ell,he⟩,⟨st,hs⟩⟩
    ∃k:At.Used,
    match Ch.kind with
    | Sum.inl _=>False
    | Sum.inr Q=>
      ∃hK:Q.2.k∈Wset,∃hSame:(⟨Q.2.k,hK⟩:Wset)=k.val,
      ∃Rt:ActualMetricGapRoute A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.C
        a D Mrect Wset time S Bsheet Mid Ends Q₁.Lift Q.2 hK ell (realGap st),
      z=Mod ((At.fixed k).z Rt.sheet)∧
      Rt.z=(At.fixed k).z Rt.sheet∧Rt.region=(At.fixed k).W Rt.sheet∧
      (∀r:I,S.R.G (Rt.β r)=(At.ref k).ξs r)∧
      (∀r:PrimitiveProperHomotopyTails.J,Rt.β ⟨r.1,r.2.1.le,r.2.2.le⟩=((At.fixed k).βstar Rt.sheet r:ℂ))∧
      ∃u:ℝ→ℂ,DifferentiableOn ℝ u Ipar∧MapsTo u Ipar (Bx (Mrect Q.2.k).M.R.W)∧
        (∀r∈Ipar,S.R.G (orientedLiteralGap D Q₁.Lift ell (realGap st) Q.2.rev r)=
          ActualALWideSheetAtlas.k a Mrect Wset ⟨Q.2.k,hK⟩ (u r))∧
        ∃x y:ℝ,x∈Icc 2 ((Mrect Q.2.k).M.R.W-2)∧y∈Ioo 0 (Mrect Q.2.k).M.R.W∧
          Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ))∧Tendsto u (𝓝[<] (1:ℝ)) (𝓝 ((y:ℂ)+Complex.I))∧
          ∀r∈Ipar,orientedLiteralGap D Q₁.Lift ell (realGap st) Q.2.rev r=
            Bsheet.L ⟨Q.2.k,hK⟩ Rt.sheet (u r)

include hw hW in
theorem actual_AL_concrete_depth_tag_one
    {ell:Fin m×ℝ}(he:ell∈Good)(hNo:ell∉Corner)
    {st:I×I}(hst:st∈actualContactGaps ((At.γ ell)⁻¹'(⋃j,Kf j))):
    ∃z:Option ℂ,actualDepthTagSpec A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends ell st z∧
      actualDepthTagSourceLink A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At
        ell st z∧
      actualDepthTagJointRoute A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends
        ell st z:=by
  classical
  let ℓ:Good:=⟨ell,he⟩
  have hγ:=At.pathEq ℓ
  have hs:st∈depthActualContacts A M P Z B D time ht Q₂ R S Good Leaf ℓ:=by
    unfold depthActualContacts
    rw [←hγ]
    exact hst
  let Name:DepthGapIndex A M P Z B D time ht Q₂ R S Good Leaf:=⟨ℓ,⟨st,hs⟩⟩
  let C:=At.Choice Name
  have hGap:realGap st∈At.Reg0.gaps ell:=by rw [At.gapExact ell he];exact ⟨st,hst,rfl⟩
  have hNear:At.γ ell st.1∈Kf C.lo:=by
    have h:=C.at0
    rw [hγ]
    simpa only [literalGap,actualContactSubpath,ContinuousMap.coe_mk,Function.comp_apply,Icc.convexComb_zero] using! h
  have hFar:At.γ ell st.2∈Kf C.hi:=by
    have h:=C.at1
    rw [hγ]
    simpa only [literalGap,actualContactSubpath,ContinuousMap.coe_mk,Function.comp_apply,Icc.convexComb_one] using! h
  cases hCase:C.kind with
  | inl L=>
    refine ⟨none,⟨C.lo,hNear,L.same ▸ hFar,L.α,?_⟩,trivial,trivial⟩
    intro r hr
    rw [hγ]
    exact (L.source r hr).symm
  | inr Q=>
    let q:=Q.2
    have hClass:concreteDepthCaseClass A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Name C=some q.k:=by
      simp only [concreteDepthCaseClass,hCase,q]
    obtain ⟨k',hk'⟩:=At.used Name q.k hClass
    let kw:Wset:=⟨q.k,hW _ q.wide (by rw [q.e_eq];simp) (by rw [q.f_eq];simp)⟩
    have hkw:k'.val=kw:=Subtype.ext hk'
    have hk:kw∈At.Used:=hkw ▸ k'.property
    let k:At.Used:=⟨kw,hk⟩
    obtain ⟨Rt,hz,hW,hβRet,hβStar,hCoord⟩:=actual_AL_metric_route_of_fixed_registry_exact_beta A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.W H1.C
      a D Mrect Wset hw time S Bsheet Mid Ends Q₁.Lift Good At.Reg0 q kw.property (At.ref k) (At.fixed k)
      ell he hNo (realGap st) hGap C.full C.inside (C.affine q.rev)
    let z:=Mod ((At.fixed k).z Rt.sheet)
    obtain ⟨R0,hR0⟩:=actual_AL_canonical_reference_of_occurrence A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.W H1.C a Mrect q C.full
    have hStar:(At.ref k).x=q.Ref.x:=(actual_AL_canonical_star_unique A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.C a (At.ref k) R0).trans hR0
    have hDiff:(C.lo)≠(C.hi):=(actual_AL_canonical_gap_fine_labels A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.W H1.C a Mrect q C.full).2.2.2.2
    have hEnds:(Ends.lo (kw,Rt.sheet)=C.lo∧Ends.hi (kw,Rt.sheet)=C.hi)∨
        (Ends.hi (kw,Rt.sheet)=C.lo∧Ends.lo (kw,Rt.sheet)=C.hi):=by
      cases h:q.rev
      · left
        exact ⟨Rt.low.trans (by simpa [h] using q.low_eq),Rt.high.trans (by simpa [h] using q.high_eq)⟩
      · right
        exact ⟨Rt.high.trans (by simpa [h] using q.high_eq),Rt.low.trans (by simpa [h] using q.low_eq)⟩
    let ψ:=actualALOrientPath q.rev Rt.ψ
    have hψ0:ψ 0∈S.P.L C.lo:=by
      cases h:q.rev
      · have he:q.low=C.lo:=by simpa [h] using q.low_eq
        simpa [ψ,h,actualALOrientPath,actualALOrientTime,he] using Rt.ψlow
      · have he:q.high=C.lo:=by simpa [h] using q.high_eq
        simpa [ψ,h,actualALOrientPath,actualALOrientTime,he] using Rt.ψhigh
    have hψ1:ψ 1∈S.P.L C.hi:=by
      cases h:q.rev
      · have he:q.high=C.hi:=by simpa [h] using q.high_eq
        simpa [ψ,h,actualALOrientPath,actualALOrientTime,he] using Rt.ψhigh
      · have he:q.low=C.hi:=by simpa [h] using q.low_eq
        simpa [ψ,h,actualALOrientPath,actualALOrientTime,he] using Rt.ψlow
    refine ⟨some z,⟨k,Rt.sheet,rfl,Rt.gain,C.lo,C.hi,hDiff,hNear,hFar,hEnds,ψ,hψ0,hψ1,?_⟩,?_,?_⟩
    · intro r hr
      have hm:=Rt.ψinterior (actualALOrientTime q.rev r) (actual_AL_orient_time_interior q.rev hr)
      simpa only [ψ,actualALOrientPath,hStar,←hz,z] using! hm
    · exact ⟨he,hs,k,Rt.sheet,rfl,hClass⟩
    · refine ⟨he,hs,k,?_⟩
      have heq:=hCase
      dsimp only [C,Name,ℓ] at heq
      rw [heq]
      exact ⟨kw.property,rfl,Rt,rfl,hz,hW,hβRet,hβStar,hCoord⟩

/-- Complete real-coordinate tag registry on exactly the
chosen noncorner labels. Every actual literal gap is
retained; only the corner mask is ignored. -/
structure ActualDepthTaggedFamily where
  reg:LiteralGaps (Star:=ℂ) Q₁.Lift Good
  gaps:reg.gaps=At.Reg0.gaps
  corner:cornerBadOriented (X:=Xf) (F:=S.R.G) a D Mrect Wset Q₁.Lift Good reg=Corner
  spec:∀ell∈Good\Corner,∀st∈actualContactGaps ((At.γ ell)⁻¹'(⋃j,Kf j)),
    actualDepthTagSpec A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends
      ell st (reg.tag ell (realGap st))
  finite:∀ell∈Good\Corner,{st:I×I|st∈actualContactGaps ((At.γ ell)⁻¹'(⋃j,Kf j))∧reg.tag ell (realGap st)≠none}.Finite
  sourceLink:∀ell∈Good\Corner,∀st∈actualContactGaps ((At.γ ell)⁻¹'(⋃j,Kf j)),
    actualDepthTagSourceLink A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At
      ell st (reg.tag ell (realGap st))
  jointRoute:∀ell∈Good\Corner,∀st∈actualContactGaps ((At.γ ell)⁻¹'(⋃j,Kf j)),
    actualDepthTagJointRoute A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends
      ell st (reg.tag ell (realGap st))

include hw hW in
theorem actual_AL_concrete_depth_tags:
    Nonempty (ActualDepthTaggedFamily A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends):=by
  classical
  have hExist(ell:Fin m×ℝ)(g:ℝ×ℝ)(he:ell∈Good\Corner∧g∈At.Reg0.gaps ell):
      ∃z:Option ℂ,∃st∈actualContactGaps ((At.γ ell)⁻¹'(⋃j,Kf j)),realGap st=g∧
        actualDepthTagSpec A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends ell st z∧
        actualDepthTagSourceLink A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At ell st z∧
        actualDepthTagJointRoute A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends ell st z:=by
    have hg:=he.2
    rw [At.gapExact ell he.1.1] at hg
    obtain ⟨st,hst,hReal⟩:=hg
    obtain ⟨z,hz⟩:=actual_AL_concrete_depth_tag_one A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf
      Wset hw hW Bsheet At Mid Ends he.1.1 he.1.2 hst
    exact ⟨z,st,hst,hReal,hz⟩
  let tag:Fin m×ℝ→(ℝ×ℝ)→Option ℂ:=fun ell g=>if h:ell∈Good\Corner∧g∈At.Reg0.gaps ell
    then Classical.choose (hExist ell g h) else none
  let Reg:LiteralGaps (Star:=ℂ) Q₁.Lift Good:={At.Reg0 with tag:=tag}
  have hSpec:∀ell∈Good\Corner,∀st∈actualContactGaps ((At.γ ell)⁻¹'(⋃j,Kf j)),
      actualDepthTagSpec A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends ell st
        (Reg.tag ell (realGap st)):=by
    intro ell he st hst
    have hg:realGap st∈At.Reg0.gaps ell:=by
      rw [At.gapExact ell he.1]
      exact ⟨st,hst,rfl⟩
    have hh:ell∈Good\Corner∧realGap st∈At.Reg0.gaps ell:=⟨he,hg⟩
    obtain ⟨st',hst',hReal,hS⟩:=Classical.choose_spec (hExist ell (realGap st) hh)
    have he':st'=st:=realGap_injective hReal
    subst st'
    simpa only [Reg,tag,dif_pos hh] using hS.1
  have hSource:∀ell∈Good\Corner,∀st∈actualContactGaps ((At.γ ell)⁻¹'(⋃j,Kf j)),
      actualDepthTagSourceLink A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At ell st
        (Reg.tag ell (realGap st)):=by
    intro ell he st hst
    have hg:realGap st∈At.Reg0.gaps ell:=by
      rw [At.gapExact ell he.1]
      exact ⟨st,hst,rfl⟩
    have hh:ell∈Good\Corner∧realGap st∈At.Reg0.gaps ell:=⟨he,hg⟩
    obtain ⟨st',hst',hReal,hS⟩:=Classical.choose_spec (hExist ell (realGap st) hh)
    have he':st'=st:=realGap_injective hReal
    subst st'
    simpa only [Reg,tag,dif_pos hh] using hS.2.1
  have hJoint:∀ell∈Good\Corner,∀st∈actualContactGaps ((At.γ ell)⁻¹'(⋃j,Kf j)),
      actualDepthTagJointRoute A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends ell st
        (Reg.tag ell (realGap st)):=by
    intro ell he st hst
    have hg:realGap st∈At.Reg0.gaps ell:=by
      rw [At.gapExact ell he.1]
      exact ⟨st,hst,rfl⟩
    have hh:ell∈Good\Corner∧realGap st∈At.Reg0.gaps ell:=⟨he,hg⟩
    obtain ⟨st',hst',hReal,hS⟩:=Classical.choose_spec (hExist ell (realGap st) hh)
    have he':st'=st:=realGap_injective hReal
    subst st'
    simpa only [Reg,tag,dif_pos hh] using hS.2.2
  refine ⟨⟨Reg,rfl,rfl,hSpec,?_,hSource,hJoint⟩⟩
  intro ell he
  apply actual_finite_cross_island_gaps Kf (fun j=>(S.P.compact j).image (A.time.A t).H.continuous)
    (fun _ _ hn=>Set.disjoint_image_of_injective (A.time.A t).H.injective (S.P.disjoint hn))
    (At.γ ell) (fun st=>Reg.tag ell (realGap st))
  intro st hst hne
  have hS:=hSpec ell he st hst
  cases hz:Reg.tag ell (realGap st) with
  | none=>exact (hne hz).elim
  | some z=>
    rw [hz] at hS
    obtain ⟨k,l,hz,hGain,i₀,i₁,hD,h0,h1,_⟩:=hS
    exact ⟨i₀,i₁,hD,h0,h1⟩

end GeneralMultibrot.ActualALMeasuredSelection
