/- Restored literal strengthened theorem: exact physical trim, chosen
outer retraction and support, all enlarged collars fixed. -/
module
public import GeneralMultibrot.PrimitiveActualCircleAtlas
public import GeneralMultibrot.ActualALThinIslandSeparation
public import GeneralMultibrot.ActualALSewnUpperCollarChosen
public import GeneralMultibrot.ActualALSewnCompactOuterTrim
public import GeneralMultibrot.ActualPrimitiveUpperSegmentChain
public import GeneralMultibrot.ActualALProperTrimEscapeArch
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function unitInterval
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALThinIslandSeparation GeneralMultibrot.ActualALSewnUpperCollarGeometry
open GeneralMultibrot.ActualALSewnUpperCollarChosen GeneralMultibrot.ActualALSewnCompactOuterTrim
open GeneralMultibrot.ActualALSewnOuterInverse GeneralMultibrot.ActualALProperThinComponents
open GeneralMultibrot.ActualPrimitiveThinEndProjection GeneralMultibrot.ActualPrimitivePhysicalCollarClamp
open GeneralMultibrot.ActualALEnlargedCollarClamp GeneralMultibrot.ActualFilledFineCover
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.RouteOrder
open GeneralMultibrot.PrimitiveActualCircleAtlas GeneralMultibrot.PrimitiveFiniteStripLiftPeriod
namespace GeneralMultibrot.ActualALSewnOuterTrimSetup
set_option maxHeartbeats 4400000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)(w:target R)
variable (M:LocalMarks (p:=p) (τ:=τ) D w)
variable {Q:Fin p→Set ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (C:PhysicalHoles B.D Q)(H:Sys (physicalDomain B.D Q) (physicalF B.D Q) P h)
variable (L:LowSystem H)(Ex:EndExhaustion (U:=B.D) (K:=Q) P h)
variable (a:Option (Fin p)→ℝ)

include C Ex in
theorem actual_outer_trim_setup_with_retraction (hd:2≤d)(hCV:Disjoint Y' (criticalValueSet d c t))
    (hA:∀i:ZMod p,0<a (some (phase i))∧a (some (phase i))<L.k (some (phase i)))
    (hJ:∀i,TauCeti.IsJordanDomain (M.V i))(hJV:∀i,closure (M.V i)⊆B.D)
    (hV:∀i,M.V i=Q (phase i)∪P (some (phase i)) '' S (a (some (phase i))))
    (hFr:∀i,frontier (M.V i)=(fun s:ℝ=>P (some (phase i)) ((s:ℂ)+(a (some (phase i)):ℂ)*Complex.I)) '' Icc 0 1)
    (hPunct:punctures R⊆⋃j,Q j)(hCnt:∀j,(punctures R∩Q j).encard≤τ)
    {η:ℝ}(hη:0<η){W₀:Set ℂ}(hW₀:IsCompact W₀)(hW₀B:W₀⊆B.D):
    ∃G:UpperCollars D w M,
      (∀i,G.r i=a (some (phase i)))∧
      (∀i,G.big i=(a (some (phase i))+L.k (some (phase i)))/2)∧
      (∀i,G.large i=sewnLarge (R:=R) H L a i)∧
      (∀i (z:Strip (G.big i)),(G.pr i z:ℂ)=P (some (phase i)) z.val)∧
      ∃r₀:ℝ,0<r₀∧r₀<L.k none/2∧r₀<η∧
      ∃V:Set ℂ,TauCeti.IsJordanDomain V∧closure V⊆B.D∧W₀⊆V∧
        (∀i,closure (M.V i)⊆V)∧(∀i,(↑) '' G.large i⊆V)∧
        B.D\closure V=P none '' S r₀∧
        frontier V=(fun s:ℝ=>P none ((s:ℂ)+(r₀:ℂ)*Complex.I)) '' Icc 0 1∧
        Disjoint (frontier V) (punctures R)∧
        let U:=region A.D V R.G
        (IsOpen U∧IsConnected U∧IsCompact (closure U)∧closure U⊆A.D∧
          closure U=region A.D (closure V) R.G∧IsPreconnected (closure U)ᶜ∧
          interior (closure U)=U∧IsSimplyConnected U)∧
        ∃b₀:ℝ,2*r₀<b₀∧b₀<L.k none∧
          ∃T:C(unitInterval×↥(target R),↥(target R)),
          (∀x,T (0,x)=x)∧(∀x,(T (1,x):ℂ)∈V)∧
          (∀s (x:target R),(x:ℂ)∈V→(T (s,x):ℂ)∈V)∧
          (∀s (x:target R),(x:ℂ)∉P none '' S b₀→T (s,x)=x)∧
          (∀s (x:target R),(x:ℂ)∈P none '' S b₀→(T (s,x):ℂ)∈P none '' S b₀)∧
          (∀i,Disjoint (((↑):target R→ℂ) '' G.large i) (P none '' S b₀))∧
          ∀i s (x:target R),x∈G.large i→T (s,x)=x:=by
  have hCount(i:ZMod p):(punctures R∩M.V i).encard≤τ:=by
    refine (Set.encard_mono (show punctures R∩M.V i⊆punctures R∩Q (phase i) from ?_)).trans (hCnt _)
    rintro z ⟨hz,hzV⟩
    rw[hV i] at hzV
    refine ⟨hz,?_⟩
    rcases hzV with hzQ|⟨u,hu,rfl⟩
    · exact hzQ
    · have huH:u∈S (h (some (phase i))) :=
        ⟨hu.1,hu.2.trans ((hA i).2.trans_le ((L.half _).trans (half_le_self (H.pos _).le)))⟩
      exact False.elim (((H.af _).maps huH).2 (hPunct hz))
  have hRank:∀i,Gen τ (ActualALSewnEnlargedIslandRank.small D w M i):=fun i=>GeneralMultibrot.ActualALSewnEnlargedIslandRank.actual_sewn_local_rank R (hJ i)
    (subset_closure.trans (hJV i)) (hCount i)
  obtain ⟨G,hrG,hbig,hLarge,hPr⟩:=actual_upper_collars_chosen D w M C H L Ex a hA hV hFr hPunct hRank
  have hBig(i:ZMod p):G.big i<h (some (phase i)):=by
    rw[hbig]
    have hL:=L.half (some (phase i))
    have hPos:=H.pos (some (phase i))
    linarith [(hA i).2]
  choose Wi hWic hWiB hWi using fun i:ZMod p=>actual_low_filled_compact_buffer C H (phase i)
    ((G.pos i).trans (G.lt i)) (hBig i)
  let W:=W₀∪⋃i,Wi i
  have hW:IsCompact W:=hW₀.union (isCompact_iUnion hWic)
  have hWB:W⊆B.D:=union_subset hW₀B (iUnion_subset hWiB)
  have hWQ:∀j,Q j⊆W:=by
    intro j
    let i:=ZMod.finEquiv p j
    have he:phase i=j:=(ZMod.finEquiv p).symm_apply_apply j
    intro z hz
    exact Or.inr (mem_iUnion.2 ⟨i,hWi i (Or.inl (he.symm ▸ hz))⟩)
  have hPuncW:punctures R⊆W:=hPunct.trans (iUnion_subset hWQ)
  have hPuncY:Disjoint (punctures R) (physicalDomain B.D Q):=
    Set.disjoint_left.2 fun z hz hy=>hy.2 (hPunct hz)
  have hLow:L.k none<h none:=((L.half _).trans_lt (half_lt_self (H.pos _)))
  have hf:∀z∈S (h none),∀v∈S (h none),z.im<min (L.k none) η→v.im<min (L.k none) η→P none z=P none v→∃n:ℤ,v=z+n:=
    fun z hz v hv hzk hvk he=>L.fibers none z ⟨hz.1,hzk.trans_le (min_le_left _ _)⟩ v ⟨hv.1,hvk.trans_le (min_le_left _ _)⟩ he
  obtain ⟨r₀,b₀,hr₀,hrb,hbh,hbk,V,hJ₀,hVB,hWV,hExt,hFront,hDis,T,h0,h1,hPres,hFix,hStay⟩:=
    actual_prescribed_compact_outer_trim B.Dopen B.Dsimply (show physicalDomain B.D Q⊆B.D from diff_subset)
      (H.af none) (H.pos none) (lt_min (L.pos none) hη) hf hW hWB hPuncW hPuncY
  have hIn:∀i,closure (M.V i)⊆V:=by
    intro i
    have hA':0<a (some (phase i)):=(hA i).1
    have hB':a (some (phase i))<G.big i:=(hrG i) ▸ G.lt i
    have hSub:=actual_closed_contour_subset_fill (Q:=Q) (P:=P) (i:=phase i) hA' hB' (hV i) (hFr i)
    exact hSub.trans ((hWi i).trans ((subset_iUnion Wi i).trans (subset_union_right.trans hWV)))
  have hBigW:∀i,((↑):target R→ℂ) '' G.large i⊆W:=by
    intro i
    rw[hLarge i]
    rintro z ⟨x,hx,rfl⟩
    change (x:ℂ)∈fill (K:=Q) (P:=P) (phase i) (Rbig H L a i) at hx
    have he:G.big i=Rbig H L a i:=hbig i
    rw[←he] at hx
    exact Or.inr (mem_iUnion.2 ⟨i,hWi i hx⟩)
  have hBigV:∀i,((↑):target R→ℂ) '' G.large i⊆V:=fun i=>(hBigW i).trans hWV
  have hFrReg:Disjoint (frontier V) (punctures R):=Set.disjoint_left.2 fun z hz hzP =>
    (hJ₀.isOpen.frontier_eq ▸ hz).2 (hWV (hPuncW hzP))
  have hAvoid:∀w∈target R,B.Q w∉criticalValueSet d c t:=by
    intro v hv hBad
    by_cases hC:v∈B.C
    · obtain ⟨z,hz,rfl⟩:=show v∈B.H '' K' from B.HC.symm ▸ hC
      have he:B.Q (B.H z)=z:=B.QH (B.KV hz)
      exact hv.2 ⟨z,⟨hz,he ▸ hBad⟩,rfl⟩
    · exact disjoint_left.1 hCV (B.exterior ⟨hv.1,hC⟩) hBad
  have hReg:∀z∈A.D,R.G z∈frontier V→deriv R.G z≠0:=fun z hz hf=>
    noncritical_filled_return_of_physical_avoidance hd c A.Dopen B.Dopen A.Qdiff B.Qdiff R.diff
      R.maps A.Qregular R.rel hz (hAvoid _ ⟨hVB (frontier_subset_closure hf),fun hP=>disjoint_left.1 hFrReg hf hP⟩)
  refine ⟨G,hrG,hbig,hLarge,hPr,r₀,hr₀,by linarith [hbk.trans_le (min_le_left _ _)],by linarith [hbk.trans_le (min_le_right _ _)],V,hJ₀,hVB,subset_union_left.trans hWV,hIn,hBigV,
    hExt,hFront,hFrReg,actual_whole_outer_inverse D hJ₀ hVB T h0 h1 hPres hd hReg,
    b₀,hrb,hbk.trans_le (min_le_left _ _),T,h0,h1,hPres,hFix,hStay,
    fun i=>hDis.mono_left (hBigW i),?_⟩
  intro i s x hx
  exact hFix s x (fun h=>disjoint_left.1 hDis (hBigW i (mem_image_of_mem _ hx)) h)

end GeneralMultibrot.ActualALSewnOuterTrimSetup
