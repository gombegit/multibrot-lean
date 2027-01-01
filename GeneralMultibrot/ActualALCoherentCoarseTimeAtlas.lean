/- Actual canonical marked coarse holes at EVERY time, all on the
same chosen sewn family. Ordinary labels are calibrated through
the genuine nonproper inclusion and its actual topological
reflection. The inner height never increases at earlier source
depth, and all local complete diagrams retain their own true
metric, rather than pulling back a global density through an
unbounded-sheet inclusion.
Recovery source pending kernel check. -/
module
public import GeneralMultibrot.CanonicalActualPaddedSideMarks
public import GeneralMultibrot.ActualALCoherentTimeInclusions
public import GeneralMultibrot.ActualALRelativeCoarseAtlas
public import GeneralMultibrot.ActualALSamePhysicalSewnMarks
public import GeneralMultibrot.ActualFilledNormalizedRingLink

@[expose] public section
open Set Filter Topology Complex Function Bornology MeasureTheory
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.ActualFilledInnerWidthMonotonicity GeneralMultibrot.ActualALSamePhysicalSewnMarks
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.ActualFilledAccessMarkTransport
open GeneralMultibrot.CanonicalActualSewnPhysicalAccessMarks GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualALChosenFullDiagram
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3400000

variable {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
  {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
  {A₀:FilledEnd (G.Y V 0) (G.K 0)}(C:CoherentTimeTower G V A₀)
  {p:ℕ}(K Mk:Fin p→Set ℂ)
  (B₀:MarkedSystem (C.A 0).D (fun i=>(C.A 0).H '' K i))

structure CoherentCoarseTimeAtlas (num:Fin p→ℕ)(r₀:Fin p→ℕ→ℝ) where
  B:∀k,MarkedSystem (C.A k).D (fun i=>(C.A k).H '' K i)
  baseEq:B 0=B₀
  incEnd:∀k i,EndTransport ((B k).P (some i)) (B₀.P (some i))
    (C.incAt 0 k (Nat.zero_le k)).G ((B k).h (some i)) (B₀.h (some i))
  fib:∀k i z,z∈S ((B k).h (some i))→∀w∈S ((B k).h (some i)),
    (B k).P (some i) z=(B k).P (some i) w→(incEnd k i).T z=(incEnd k i).T w→z=w
  height:∀k i,(B k).h (some i)≤B₀.h (some i)
  r:ℕ→Fin p→ℕ→ℝ
  cal:∀k i v,(incEnd k i).k (r k i v)=r₀ i v
  mark:∀k i x,x∈actualSewnRealRayMarks hd c (Mk i) (C.A k).H ((B k).refl i)↔
    ∃v:Fin (num i),∃n:ℤ,x=r k i v+n
  lt:∀k i v,v<num i → r k i v<r k i (v+1)
  per:∀k i,r k i (num i)=r k i 0+1

/-- Coarse-hole atlas of all the genuinely earlier filled surfaces,
with exactly the caller's chosen depth-zero mark list. -/
theorem actual_AL_coherent_coarse_time_atlas (hc:c∈multibrotSet d)(hp:2≤p)
    (hK:∀i,K i⊆G.K 0)(hCc:∀i,IsCompact (K i))(hCn:∀i,IsPreconnected (K i))
    (hCf:∀i,IsPreconnected (K i)ᶜ)(hNt:∀i,(K i).Nontrivial)
    (hCd:∀i j,i≠j→Disjoint (K i) (K j))(hGlob:∀i,K i⊆filledJuliaSet d c)(hMk:∀i,Mk i⊆K i)
    (num:Fin p→ℕ)(r₀:Fin p→ℕ→ℝ)
    (hLt:∀i v,v<num i → r₀ i v<r₀ i (v+1))(hPer:∀i,r₀ i (num i)=r₀ i 0+1)
    (hMark:∀i x,x∈actualSewnRealRayMarks hd c (Mk i) (C.A 0).H (B₀.refl i)↔
      ∃v:Fin (num i),∃n:ℤ,x=r₀ i v+n):
    Nonempty (CoherentCoarseTimeAtlas C K Mk B₀ num r₀):=by
  classical
  have hSub(k:ℕ)(i:Fin p):K i⊆G.K k:=(hK i).trans (G.nested_caps (Nat.zero_le k))
  have hB(k:ℕ):Nonempty (MarkedSystem (C.A k).D (fun i=>(C.A k).H '' K i)):=by
    let A:=C.A k
    let D:=fun i:Fin p=>A.H '' K i
    have hD:PhysicalHoles A.D D:=⟨hp,A.Dopen,fun i=>(hCc i).image A.H.continuous,
      fun i=>((image_mono (hSub k i)).trans A.HC.le).trans A.CD,
      fun i j he=>Set.disjoint_image_of_injective A.H.injective (hCd i j he)⟩
    exact actual_AL_physical_marked_end_system hD A.Dbounded A.Dsimply
      (fun i=>(hCn i).image _ A.H.continuous.continuousOn)
      (fun i=>by rw [←A.H.image_compl];exact (hCf i).image _ A.H.continuous.continuousOn)
      (fun i=>(hNt i).image A.H.injective)
  let B:∀k,MarkedSystem (C.A k).D (fun i=>(C.A k).H '' K i):=
    fun k=>if hk:k=0 then hk.symm ▸ B₀ else Classical.choice (hB k)
  have hB0:B 0=B₀:=by simp [B]
  have hUnion:⋃i,K i⊆G.K 0:=iUnion_subset hK
  have hTransport(k:ℕ):
      ∃U:∀i,EndTransport ((B k).P (some i)) (B₀.P (some i))
        (C.incAt 0 k (Nat.zero_le k)).G ((B k).h (some i)) (B₀.h (some i)),
        ∀i z,z∈S ((B k).h (some i))→∀w∈S ((B k).h (some i)),
          (B k).P (some i) z=(B k).P (some i) w→(U i).T z=(U i).T w→z=w:=by
    let A:=C.A k
    let Z:=C.A 0
    let I:=C.incAt 0 k (Nat.zero_le k)
    have hX:A.D\A.H '' (⋃i,K i)=physicalDomain A.D (fun i=>A.H '' K i):=by rw [image_iUnion];rfl
    have hY:Z.D\Z.H '' (⋃i,K i)=physicalDomain Z.D (fun i=>Z.H '' K i):=by rw [image_iUnion];rfl
    obtain ⟨hCc₀,hCn₀,hCf₀,hNt₀⟩:=G.K_geometry 0
    obtain ⟨U,hU⟩:=actual_filled_inner_end_transports A Z hCc₀ hCn₀ hCf₀ hNt₀
      I.openO I.KO I.AO I.BO K hK hCc I.diff (I.earlierMaps _ hUnion) I.phys
      (hX.symm ▸ (B k).S) (hY.symm ▸ B₀.S)
      (fun i=>hX.symm ▸ (B k).Uend i) (fun i=>hY.symm ▸ B₀.Uend i)
    exact ⟨fun i=>U (some i) (mem_range_self i),fun i=>hU (some i) (mem_range_self i)⟩
  choose U hUF using hTransport
  have hM(k:ℕ)(i:Fin p)(x:ℝ):
      x∈actualSewnRealRayMarks hd c (Mk i) (C.A k).H ((B k).refl i)↔
        (U k i).k x∈actualSewnRealRayMarks hd c (Mk i) (C.A 0).H (B₀.refl i):=by
    let A:=C.A k
    have hX:A.D\A.H '' (⋃i,K i)=physicalDomain A.D (fun i=>A.H '' K i):=by rw [image_iUnion];rfl
    exact actual_same_physical_sewn_marks hd hc A (C.A 0) (C.incAt 0 k (Nat.zero_le k))
      (hCc i) (hSub k i) (hK i) (hGlob i) (hMk i) (subset_iUnion K i) (iUnion_subset hGlob)
      ((B k).ext i) (B₀.ext i) (hX.symm ▸ (B k).Uend i) ((B k).refl i) (B₀.refl i) (U k i) x
  let r:ℕ→Fin p→ℕ→ℝ:=fun k i v=>Classical.choose ((U k i).ks (r₀ i v))
  have hCal(k:ℕ)(i:Fin p)(v:ℕ):(U k i).k (r k i v)=r₀ i v:=Classical.choose_spec ((U k i).ks (r₀ i v))
  refine ⟨⟨B,hB0,U,hUF,?_,r,hCal,?_,?_,?_⟩⟩
  · intro k i
    simpa using actual_horizontal_strip_degree_bound ((B k).S.pos _) (show (0:ℤ)<1 by norm_num)
      (U k i).d (U k i).m (fun z hz=>by simpa using (U k i).per z hz)
  · intro k i x
    rw [hM,hMark]
    constructor
    · rintro ⟨v,n,he⟩
      exact ⟨v,n,(U k i).km.injective (by rw [he,real_boundary_int_shift,hCal])⟩
    · rintro ⟨v,n,rfl⟩
      exact ⟨v,n,by rw [real_boundary_int_shift,hCal]⟩
  · intro k i v hv
    exact (U k i).km.lt_iff_lt.mp (by rw [hCal,hCal];exact hLt i v hv)
  · intro k i
    exact (U k i).km.injective (by rw [hCal,(U k i).kp,hCal,hPer])

variable {num:Fin p→ℕ}{r₀:Fin p→ℕ→ℝ}
    (B:CoherentCoarseTimeAtlas C K Mk B₀ num r₀)

theorem CoherentCoarseTimeAtlas.padded_calibrated (k:ℕ)(i:Fin p)(b:ℕ):
    (∀j:Fin b,(B.incEnd k i).k (paddedLo num (B.r k) i j)=paddedLo num r₀ i j)∧
      ∀j:Fin b,(B.incEnd k i).k (paddedHi num (B.r k) i j)=paddedHi num r₀ i j:=by
  constructor <;> intro j <;> by_cases hj:j.val<num i <;> simp [paddedLo,paddedHi,hj,B.cal]

/-- Genuine complete local diagram at each time. The local metric
cost is paid in its own analytic surface, never by pulling it back
through a potentially infinite-sheet outer nonproper inclusion. -/
theorem CoherentCoarseTimeAtlas.local_diagram (hp:2≤p)
    (hK:∀i,K i⊆G.K 0)(hC:∀i,IsCompact (K i))(hDis:∀i j,i≠j→Disjoint (K i) (K j))(k:ℕ):
    let S:=B.B k
    ∃(m:ℕ)(a:Fin m→Arc S.P S.h)(D:MeasuredCanonicalFamily S.S a)(J:Finset (Fin m)),
      m≤14*p∧J.card≤3*p∧
      (∀i j,i≠j→¬(a i).Rel S.S.pos (a j))∧
      (∀a':Arc S.P S.h,2<a'.wid→∃i,a'.Rel S.S.pos (a i))∧
      (∀e,∑k∈J,incid a k e*D.X k≤1/S.h e)∧
      (∑e,(1/S.h e-∑k∈J,incid a k e*D.X k)≤53*p)∧
      ∀e,1/S.h e-∑k∈J,incid a k e*(a k).ell≤53*p:=by
  intro S
  let A:=C.A k
  have hSub(i:Fin p):K i⊆G.K k:=(hK i).trans (G.nested_caps (Nat.zero_le k))
  let P:PhysicalHoles A.D (fun i=>A.H '' K i):=⟨hp,A.Dopen,fun i=>(hC i).image A.H.continuous,
    fun i=>((image_mono (hSub i)).trans A.HC.le).trans A.CD,
    fun i j he=>Set.disjoint_image_of_injective A.H.injective (hDis i j he)⟩
  obtain ⟨m,a,D,J,hm,hJ,hN,hF,hI,hE,hEI,_⟩:=actual_AL_full_diagram_on_marked_system P S
  exact ⟨m,a,D,J,hm,hJ,hN,hF,hI,hE,hEI⟩

end GeneralMultibrot.ActualALMeasuredSelection
