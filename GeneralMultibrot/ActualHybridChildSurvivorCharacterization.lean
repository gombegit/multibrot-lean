/-
Private general-degree Multibrot. Exact membership criterion for
any future physical periodic mark in an actual old chart's true
satellite child. A mark whose orbit avoids the older divider is
in the child iff the actual physical characteristic-value sector
contains every q-return of its first old-return image. This is
the needed physical itinerary characterization through ancestors,
not an assumed symbolic tuning transfer.
-/
module
public import GeneralMultibrot.ActualCommonRayPairOrbitTransfer
public import GeneralMultibrot.ActualSatelliteSurvivorsCap

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualCommonRayPairOrbitTransfer
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualShortestPortraitSector
noncomputable section
namespace GeneralMultibrot.ActualHybridChildSurvivorCharacterization
set_option maxHeartbeats 1700000

/-- Every iterate of a physical periodic mark retains its exact period,
so an earlier divider of a distinct exact period is never visited. -/
theorem actual_distinct_exact_period_orbit_avoids_mark {d p n:ℕ} {c z b:ℂ}
    (hz:ExactPeriodicPoint d c z p) (hb:ExactPeriodicPoint d c b n) (hne:p≠n) :
    ∀ j:ℕ,(criticalIter d c)^[j] z≠b:=by
  intro j hj
  have h:=exact_periodic_shift hz j
  change orbitPoint d c z j=b at hj
  rw [hj] at h
  exact hne (h.2.symm.trans hb.2)

/-- True old chart, true next satellite model return with exact
characteristic-value fill and survivor inclusion. Then ALL physical
old-fill points whose q-return value itinerary avoids the older
divider satisfy the exact new-model little-fill membership
characterization. -/
theorem actual_hybrid_child_survivor_characterization {d n q:ℕ}
    (hd:2≤d) (hcq:0<q) {c a b:ℂ} (ha:a∈multibrotSet d)
    (L:LittleReturn d c n) (Lc:LittleReturn d a q)
    {J:ℂ→ℂ} {V0 S:Set ℂ}
    (hJi:InjOn J L.V) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill L=filledJuliaSet d a) (hb:b∈littleFill L)
    {P Q:ℝ} (hPQ:P<Q) (hQ1:Q<P+1)
    (hP:P∈landingAngles d hd a (J b)) (hQ:Q∈landingAngles d hd a (J b))
    (hSel:J '' (littleFill L∩S)=filledJuliaSet d a∩gapSector hd a (J b) P Q)
    (hChildClosed:criticalIter d a '' littleFill Lc⊆closure (gapSector hd a (J b) P Q))
    (hChildExact:littleFill Lc=(criticalIter d a) ⁻¹' (criticalIter d a '' littleFill Lc))
    (hSurvivor:∀w∈filledJuliaSet d a,
      (∀j:ℕ,((criticalIter d a)^[q])^[j] w∈gapSector hd a (J b) P Q)→
        w∈criticalIter d a '' littleFill Lc)
    {z:ℂ} (hz:z∈littleFill L)
    (hAvoid:∀j:ℕ,(((criticalIter d c)^[n])^[q])^[j] ((criticalIter d c)^[n] z)≠b) :
    J z∈littleFill Lc ↔ ∀j:ℕ,(((criticalIter d c)^[n])^[q])^[j] ((criticalIter d c)^[n] z)∈S := by
  let f:=criticalIter d c
  let F:=f^[n]
  let g:=criticalIter d a
  let G:=g^[q]
  let K:=littleFill L
  let Kc:=littleFill Lc
  let T:=gapSector hd a (J b) P Q
  let K1:=g '' Kc
  have hUV:L.U⊆L.V:=subset_closure.trans L.closureIn
  have hKVL:K⊆L.V:=(littleFill_subset_U L).trans hUV
  have hF:MapsTo F K K:=fun _ hw=>littleFill_return_invariant L hw
  have hzF:F z∈K:=hF hz
  have hJz:J (F z)=g (J z):=hConj z (hKV hz)
  have hzj:∀j:ℕ,(F^[q])^[j] (F z)∈K:=fun j=>((hF.iterate q).iterate j) hzF
  have hJj:∀j:ℕ,J (F^[j] (F z))=g^[j] (J (F z)):=by
    intro j;induction j with
    | zero=>rfl
    | succ j ih=>
      rw [iterate_succ_apply' F j (F z),iterate_succ_apply' g j (J (F z))]
      have e:J (F (F^[j] (F z)))=g (J (F^[j] (F z))):=
        hConj _ (hKV ((hF.iterate j) hzF))
      rw [e,ih]
  have hModelEq:∀j:ℕ,J ((F^[q])^[j] (F z))=G^[j] (g (J z)):=by
    intro j
    rw [←hJz]
    simpa only [G,iterate_mul] using hJj (q*j)
  have hStage:∀j:ℕ,(F^[q])^[j] (F z)∈S↔G^[j] (g (J z))∈T:=by
    intro j
    have e:=actual_hybrid_sector_all_orbit_membership L hJi hKV hVU hConj hImg hSel hzF (q*j)
    rw [hJz] at e
    simpa only [F,G,iterate_mul] using e
  have hPland:Tendsto (fun t=>physicalStrip hd a (t,P)) (𝓝[>] 0) (𝓝 (J b)):=by
    simp only [physicalStrip_eq_angle_ray];exact hP
  have hQland:Tendsto (fun t=>physicalStrip hd a (t,Q)) (𝓝[>] 0) (𝓝 (J b)):=by
    simp only [physicalStrip_eq_angle_ray];exact hQ
  have hLine:=actual_closed_pair_line hd ha hPland hQland
  have hK1K:K1⊆filledJuliaSet d a:=by
    rintro _ ⟨w,hw,rfl⟩
    have e:w∈filledJuliaSet d a:=littleCycle_subset_filled hcq Lc (mem_littleCycle.2 ⟨0,hcq,w,hw,rfl⟩)
    rw [←preimage_filledJuliaSet hd a] at e
    exact e
  have hK1Inv:MapsTo G K1 K1:=by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨G w,littleFill_return_invariant Lc hw,?_⟩
    change g (g^[q] w)=g^[q] (g w)
    rw [←iterate_succ_apply' g q w,iterate_succ_apply g q w]
  constructor
  · intro hJ j
    have hVal0:g (J z)∈K1:=mem_image_of_mem g hJ
    have hValj:G^[j] (g (J z))∈K1:=(hK1Inv.iterate j) hVal0
    have hCl:G^[j] (g (J z))∈closure T:=hChildClosed hValj
    have hNe:G^[j] (g (J z))≠J b:=by
      intro he
      have he':J ((F^[q])^[j] (F z))=J b:=(hModelEq j).trans he
      exact hAvoid j (hJi (hKVL (hzj j)) (hKVL hb) he')
    have hIn:G^[j] (g (J z))∈T:=by
      rcases CutTopology.closure_comp hLine.1 _ hCl with h|h
      · exact h
      · have e:G^[j] (g (J z))∈({J b}:Set ℂ):=
          hLine.2 ▸ (show G^[j] (g (J z))∈filledJuliaSet d a∩
            (actualClosedRay hd a P (J b)∪actualClosedRay hd a Q (J b)) from ⟨hK1K hValj,h⟩)
        exact (hNe e).elim
    exact (hStage j).2 hIn
  · intro h
    have hVal:g (J z)∈filledJuliaSet d a:=by
      rw [←hJz,←hImg]
      exact mem_image_of_mem J hzF
    have hIn:∀j:ℕ,G^[j] (g (J z))∈T:=fun j=>(hStage j).1 (h j)
    have hK1:g (J z)∈K1:=hSurvivor _ hVal hIn
    rw [hChildExact]
    exact hK1

end GeneralMultibrot.ActualHybridChildSurvivorCharacterization
