/- The actual next time piece is the literal affine subgap of the
original deepest completed leaf. Exact whole selected inverse
obstacles and genuine return composition prove this, rather than
postulating a successor graph. Reconstructed source pending check. -/
module
public import GeneralMultibrot.ActualALAllTimePieceReturn
public import GeneralMultibrot.ActualNestedFilledReturnSquare

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualFineIslandComponentChain GeneralMultibrot.ActualFilledReturnCommutation
open GeneralMultibrot.ActualDLFilledPrunedTreeCover GeneralMultibrot.ActualNestedFilledReturnSquare
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualNestedTimePieceGapTransport
open GeneralMultibrot.ActualPhaseAFinePeriodicDegree GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualALRealizationStep
noncomputable section
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2800000

/-- The actual positive iterate composition is unique on the
chosen sewn charts through the common genuine compact cap. -/
theorem actual_AL_marked_return_comp
    {Y₀ Y₁ Y₂ K₀ K₁ K₂:Set ℂ}(D₀:FilledEnd Y₀ K₀)(D₁:FilledEnd Y₁ K₁)(D₂:FilledEnd Y₂ K₂)
    {F G:ℂ→ℂ}{n m l:ℕ}
    (R₁:MarkedReturn D₂ D₁ F n)(R₂:MarkedReturn D₁ D₀ G m)
    (R:MarkedReturn D₂ D₀ (G∘F) l)(hC:D₂.C.Nonempty):
    EqOn (R₂.G∘R₁.G) R.G D₂.D:=by
  obtain ⟨z,hz⟩:=hC
  refine actual_filled_marked_compositions_equal D₀ D₂.Dsimply.isPathConnected.isConnected.isPreconnected
    (R₂.diff.continuousOn.comp R₁.diff.continuousOn R₁.maps) R.diff.continuousOn
    (R₂.maps.comp R₁.maps) ?_ (D₂.CD hz) (R₂.cap (R₁.cap hz)) (R.cap hz)
  intro z hz
  change D₀.Q (R₂.G (R₁.G z))=D₀.Q (R.G z)
  rw [R₂.rel _ (R₁.maps hz),R₁.rel _ hz,R.rel _ hz]
  rfl

private theorem actual_AL_convexComb_strict {s t:I}(hst:s<t):
    StrictMono (Icc.convexComb s t):=by
  intro a b hab
  change ((Icc.convexComb s t a:I):ℝ)<((Icc.convexComb s t b:I):ℝ)
  rw [Icc.coe_convexComb,Icc.coe_convexComb]
  have hst':(s:ℝ)<(t:ℝ):=hst
  have hab':(a:ℝ)<(b:ℝ):=hab
  nlinarith [mul_pos (sub_pos.mpr hst') (sub_pos.mpr hab')]

private theorem actual_AL_convexComb_surj {s t:I}(hst:s<t):
    ∀v∈Icc s t,∃u:I,Icc.convexComb s t u=v:=by
  intro v hv
  have hs:(s:ℝ)<(t:ℝ):=hst
  let r:ℝ:=((v:ℝ)-(s:ℝ))/((t:ℝ)-(s:ℝ))
  have hDen:0<(t:ℝ)-(s:ℝ):=sub_pos.mpr hs
  have hr:r∈Icc (0:ℝ) 1:=⟨div_nonneg (sub_nonneg.mpr hv.1) hDen.le,
    (div_le_one hDen).2 (by linarith [show (v:ℝ)≤(t:ℝ) from hv.2])⟩
  refine ⟨⟨r,hr⟩,Subtype.ext ?_⟩
  rw [Icc.coe_convexComb]
  dsimp [r]
  field_simp [hDen.ne']
  <;> ring

/-- An exact inner contact gap of a normalized parent interval is
a full original contact gap. Literally all points of both affine
parametrizations coincide, including their endpoints. -/
theorem actual_AL_real_contact_gap_affine {C:Set I}{st:I×I}(hst:st.1<st.2)
    {ab:I×I}(hab:ab∈actualContactGaps ((Icc.convexComb st.1 st.2)⁻¹'C)):
    let w:=(Icc.convexComb st.1 st.2 ab.1,Icc.convexComb st.1 st.2 ab.2)
    w∈actualContactGaps C∧∀v:I,Icc.convexComb w.1 w.2 v=
      Icc.convexComb st.1 st.2 (Icc.convexComb ab.1 ab.2 v):=by
  intro w
  let f:=Icc.convexComb st.1 st.2
  have hm:=actual_AL_convexComb_strict hst
  refine ⟨⟨hab.1,hab.2.1,hm hab.2.2.1,?_⟩,?_⟩
  · intro u hu hCu
    have hI:u∈Icc st.1 st.2:=⟨(Icc.le_convexComb hst.le ab.1).trans hu.1.le,
      hu.2.le.trans (Icc.convexComb_le hst.le ab.2)⟩
    obtain ⟨v,hv⟩:=actual_AL_convexComb_surj hst u hI
    have hV:v∈Ioo ab.1 ab.2:=⟨hm.lt_iff_lt.mp (by rw [hv];exact hu.1),
      hm.lt_iff_lt.mp (by rw [hv];exact hu.2)⟩
    exact hab.2.2.2 v hV (show Icc.convexComb st.1 st.2 v ∈ C from hv.symm ▸ hCu)
  · intro v
    apply Subtype.ext
    dsimp only [w]
    simp only [Icc.coe_convexComb]
    ring

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
  {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
  {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}
  (A:PhysicalLagContext G V A₀ N)
  {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')

include A in
/-- At any selected earlier cap the true relative polynomial
return carries its whole old central component to the preceding
one; this is a physical consequence of the normalized full compact
preimage identity. -/
theorem actual_AL_time_cap_return {s t:ℕ}:
    MapsTo ((criticalIter d c)^[towerPeriod base T.q (j+1)*t]) (G.K (s+t)) (G.K s):=by
  obtain ⟨_,hImg,hConj⟩:=A.normalized_iterate
  intro z hz
  have hJ:A.support.J z∈((criticalIter d A.support.a)^[s+t])⁻¹'(A.support.J ''G.K 0):=
    hImg (s+t) ▸ mem_image_of_mem _ hz
  have hF:=hConj (s+t) t z hz
  have hNew:A.support.J ((criticalIter d c)^[towerPeriod base T.q (j+1)*t] z)∈
      ((criticalIter d A.support.a)^[s])⁻¹'(A.support.J ''G.K 0):=by
    rw [hF]
    change ((criticalIter d A.support.a)^[s]) (((criticalIter d A.support.a)^[t]) (A.support.J z))∈A.support.J '' G.K 0
    rwa [←iterate_add_apply]
  obtain ⟨w,hw,he⟩:=(hImg s).symm ▸ hNew
  exact A.support.J.injective he ▸ hw

theorem relativeCoarseUnion_maps:
    MapsTo ((criticalIter d c)^[towerPeriod base T.q (j+1)]) (relativeCoarseUnion A M) (relativeCoarseUnion A M):=by
  obtain ⟨_,_,hConj⟩:=A.normalized_iterate
  intro z hz
  obtain ⟨r,hr⟩:=mem_iUnion.mp hz
  have hZ:A.support.J z∈actualFlower (M.S (i+1)).P.L r:=M.packet.Cimg r ▸ mem_image_of_mem _ hr
  let r':=finRotate (towerPeriod 1 T'.relative (i+1)) r
  have hJ:criticalIter d A.support.a (A.support.J z)∈actualFlower (M.S (i+1)).P.L r':=
    actual_flower_forward_rotate (M.S (i+1)).P.L r hZ
  have hE:A.support.J ((criticalIter d c)^[towerPeriod base T.q (j+1)] z)=criticalIter d A.support.a (A.support.J z):=by
    simpa only [Nat.mul_one,iterate_one] using hConj 0 1 z (relativeCoarseUnion_sub A M hz)
  obtain ⟨w,hw,he⟩:=(M.packet.Cimg r').symm ▸ hJ
  exact mem_iUnion.mpr ⟨r',A.support.J.injective (he.trans hE.symm) ▸ hw⟩

theorem relativeTimeObstacle_nested {t l:ℕ}(ht:t≤l):
    relativeTimeObstacle A M t⊆relativeTimeObstacle A M l:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[towerPeriod base T.q (j+1)]
  rintro z ⟨hz,hF⟩
  refine ⟨G.nested_caps ht hz,?_⟩
  have hT:F^[t] z∈relativeCoarseUnion A M:=by
    rw [←iterate_mul];exact hF
  change ((criticalIter d c)^[towerPeriod base T.q (j+1)*l]) z∈relativeCoarseUnion A M
  rw [iterate_mul,show l=l-t+t by omega,iterate_add_apply]
  exact ((relativeCoarseUnion_maps A M).iterate (l-t)) hT

/-- Preimage of the exact time-s obstacle under a t-return on
a deeper selected compact is exactly the time-(s+t) obstacle.
This identity concerns all inverse components, not merely the
one reached by the given path. -/
theorem actual_AL_refined_time_obstacle {s t l:ℕ}(hl:s+t≤l):
    G.K l∩((criticalIter d c)^[towerPeriod base T.q (j+1)*t])⁻¹'(relativeTimeObstacle A M s)=
      relativeTimeObstacle A M (s+t):=by
  let n:=towerPeriod base T.q (j+1)
  let f:=criticalIter d c
  have hEq:∀z, f^[n*s] (f^[n*t] z)=f^[n*(s+t)] z:=by
    intro z;rw [←iterate_add_apply,Nat.mul_add]
  ext z
  constructor
  · rintro ⟨hz,hzF⟩
    have hF:f^[n*(s+t)] z∈relativeCoarseUnion A M:=by rw [←hEq];exact hzF.2
    exact (actual_AL_all_time_physical_preimage A M hl) ▸ (show z∈G.K l∩(f^[n*(s+t)])⁻¹'(relativeCoarseUnion A M) from ⟨hz,hF⟩)
  · rintro ⟨hz,hzF⟩
    exact ⟨G.nested_caps hl hz,⟨actual_AL_time_cap_return A (s:=s) (t:=t) hz,
      by change f^[n*s] (f^[n*t] z)∈relativeCoarseUnion A M;rw [hEq];exact hzF⟩⟩

variable {l t:ℕ}(R:AllTimePieceReturn A M l t)

/-- Exact selected deeper path's next obstacle contact times,
after the actual t-return of a literal original path piece. -/
theorem AllTimePieceReturn.refinement_contacts {s:ℕ}(hl:s+t≤l)
    (γ:C(I,ℂ))(hγ:∀v,γ v∈(A.time.A l).D)(st:I×I):
    let δ:=literalGap γ st
    let β:=actualReturnPath (A.time.A l) (A.time.A (l-t)) R.R δ
      (fun v=>hγ (Icc.convexComb st.1 st.2 v))
    β⁻¹'((A.time.A (l-t)).H ''relativeTimeObstacle A M s)=
      (Icc.convexComb st.1 st.2)⁻¹'(γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M (s+t))):=by
  intro δ β
  have hSub:relativeTimeObstacle A M s⊆G.K (l-t):=
    inter_subset_left.trans (G.nested_caps (by omega))
  have hEq:=actual_filled_cap_pruned_preimage_eq (A.time.A l) (A.time.A (l-t)) R.R hSub
  rw [actual_AL_refined_time_obstacle A M hl] at hEq
  ext v
  have hD:δ v∈(A.time.A l).D:=hγ _
  change R.R.G (δ v)∈(A.time.A (l-t)).H ''relativeTimeObstacle A M s↔
    δ v∈(A.time.A l).H ''relativeTimeObstacle A M (s+t)
  constructor
  · intro hv
    exact hEq ▸ (show δ v∈(A.time.A l).D∩R.R.G⁻¹'((A.time.A (l-t)).H ''relativeTimeObstacle A M s) from ⟨hD,hv⟩)
  · intro hv
    exact (hEq.symm ▸ hv).2

/-- A literal successor gap of the returned earlier physical
time piece is the actual return of a true time-(s+t) gap of the
same original deepest leaf. Both proper return maps agree on the
same affine parametrization. -/
theorem AllTimePieceReturn.next_piece {s:ℕ}(hl:s+t≤l)
    (R':MarkedReturn (A.time.A (l-t)) (A.time.A (l-(s+t)))
      ((criticalIter d c)^[towerPeriod base T.q (j+1)*s]) (d^s))
    (Rnext:AllTimePieceReturn A M l (s+t))
    (γ:C(I,ℂ))(hγ:∀v,γ v∈(A.time.A l).D)(st:I×I)
    (hst:st∈actualContactGaps (γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M t))):
    let δ:=literalGap γ st
    let β:=actualReturnPath (A.time.A l) (A.time.A (l-t)) R.R δ
      (fun v=>hγ (Icc.convexComb st.1 st.2 v))
    ∀ab∈actualContactGaps (β⁻¹'((A.time.A (l-t)).H ''relativeTimeObstacle A M s)),
      ∃w∈actualContactGaps (γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M (s+t))),
        actualReturnPath (A.time.A (l-t)) (A.time.A (l-(s+t))) R' (literalGap β ab)
          (fun v=>R.R.maps (hγ (Icc.convexComb st.1 st.2 (Icc.convexComb ab.1 ab.2 v))))=
        actualReturnPath (A.time.A l) (A.time.A (l-(s+t))) Rnext.R (literalGap γ w)
          (fun v=>hγ (Icc.convexComb w.1 w.2 v)):=by
  intro δ β ab hab
  have hContact:=R.refinement_contacts A M hl γ hγ st
  have hab':ab∈actualContactGaps ((Icc.convexComb st.1 st.2)⁻¹'
      (γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M (s+t)))):=hContact ▸ hab
  obtain ⟨hGap,hParam⟩:=actual_AL_real_contact_gap_affine hst.2.2.1 hab'
  let w:=(Icc.convexComb st.1 st.2 ab.1,Icc.convexComb st.1 st.2 ab.2)
  let n:=towerPeriod base T.q (j+1)
  let f:=criticalIter d c
  have hComp:(f^[n*s])∘(f^[n*t])=f^[n*(s+t)]:=by rw [Nat.mul_add,iterate_add]
  have hTransport : ∀ g : ℂ → ℂ, g = f^[n*(s+t)] →
      ∃ Rn : MarkedReturn (A.time.A l) (A.time.A (l-(s+t))) g (d^(s+t)), Rn.G = Rnext.R.G := by
    intro g hg
    subst g
    exact ⟨Rnext.R,rfl⟩
  obtain ⟨Rn,hRn⟩ := hTransport _ hComp
  have hC:(A.time.A l).C.Nonempty:=⟨(A.time.A l).H 0,(A.time.A l).HC ▸ mem_image_of_mem _ (G.zero_mem l)⟩
  have hEq:=actual_AL_marked_return_comp (A.time.A (l-(s+t))) (A.time.A (l-t)) (A.time.A l)
    R.R R' Rn hC
  have hEq':EqOn (R'.G∘R.R.G) Rnext.R.G (A.time.A l).D:=by rw [←hRn];exact hEq
  refine ⟨w,hGap,?_⟩
  ext v
  change R'.G (R.R.G (γ (Icc.convexComb st.1 st.2 (Icc.convexComb ab.1 ab.2 v))))=
    Rnext.R.G (γ (Icc.convexComb w.1 w.2 v))
  rw [hParam]
  exact hEq' (hγ _)

end GeneralMultibrot.ActualALMeasuredSelection
