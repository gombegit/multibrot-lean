/- AL6.3 physical periodic-to-fan hop: the actual bounding tip
ray lies between the same two OLD coarse marks as the original
periodic entrance. Key: discard the new fine tip marks from the
mark census, retaining precisely the old rays for a common wider
fine interval. The tip is not itself an old mark, by distinct
actual landing points. A tiny folded true tip access provides the
needed proper path in the preassigned actual fine strip. -/
module
public import GeneralMultibrot.CanonicalActualPeriodicPrefixSameSide
public import GeneralMultibrot.CanonicalLandedArcMark
public import GeneralMultibrot.ActualALClosedRayFamilyMarked

@[expose] public section
open Set Filter Topology Complex Function Metric unitInterval Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualALClosedRayFamily
noncomputable section
namespace GeneralMultibrot.ActualALFanTipCoarseSide
set_option maxHeartbeats 2400000

/-- A closed nonempty integer-periodic real mark census determines
a genuine consecutive interval containing any whole mark-free
closed real segment, including both endpoints. -/
theorem actual_common_consecutive_interval {M:Set ℝ}(hM:IsClosed M)(hn:M.Nonempty)
    (hPer:∀x∈M,∀n:ℤ,x+n∈M){x y:ℝ}(hFree:Disjoint M (Icc (min x y) (max x y))):
    ∃a b:ℝ,a∈M∧b∈M∧Disjoint M (Ioo a b)∧x∈Ioo a b∧y∈Ioo a b:=by
  let L:=M∩Iic (min x y)
  let U:=M∩Ici (max x y)
  obtain ⟨z,hz⟩:=hn
  obtain ⟨n,hn⟩:=exists_int_lt (min x y-z)
  obtain ⟨m,hm⟩:=exists_int_gt (max x y-z)
  have hLn:L.Nonempty:=⟨z+n,hPer _ hz n,by change z+(n:ℝ)≤min x y;linarith⟩
  have hUn:U.Nonempty:=⟨z+m,hPer _ hz m,by change max x y≤z+(m:ℝ);linarith⟩
  let a:=sSup L
  let b:=sInf U
  have hA:IsGreatest L a:=(hM.inter isClosed_Iic).isGreatest_csSup hLn ⟨min x y,fun _ hz=>hz.2⟩
  have hB:IsLeast U b:=(hM.inter isClosed_Ici).isLeast_csInf hUn ⟨max x y,fun _ hz=>hz.2⟩
  have ha:a<min x y:=lt_of_le_of_ne hA.1.2 (fun he=>disjoint_left.mp hFree hA.1.1
    ⟨he.ge,hA.1.2.trans (show min x y≤max x y from min_le_max)⟩)
  have hb:max x y<b:=lt_of_le_of_ne hB.1.2 (fun he=>disjoint_left.mp hFree hB.1.1
    ⟨(show min x y≤max x y from min_le_max).trans he.le,he.ge⟩)
  refine ⟨a,b,hA.1.1,hB.1.1,disjoint_left.mpr ?_,
    ⟨ha.trans_le (min_le_left _ _),(le_max_left _ _).trans_lt hb⟩,
    ⟨ha.trans_le (min_le_right _ _),(le_max_right _ _).trans_lt hb⟩⟩
  intro w hw hW
  by_cases h:w≤min x y
  · exact hW.1.not_ge (hA.2 ⟨hw,h⟩)
  · by_cases h':max x y≤w
    · exact hW.2.not_ge (hB.2 ⟨hw,h'⟩)
    · exact disjoint_left.mp hFree hw ⟨(lt_of_not_ge h).le,(lt_of_not_ge h').le⟩

theorem actual_unit_mark_common_interval {θ P:ℂ→ℂ}{h:ℝ}(R:ReflectedOrdinaryEnd θ P h)
    {C:Set ℂ}(hC:IsClosed C)(hCn:C.Nonempty)(hUnit:∀z∈C,‖z‖=1)
    {x y:ℝ}(hFree:Disjoint (R.axisPhase ⁻¹' C) (Icc (min x y) (max x y))):
    ∃a b:ℝ,a∈R.axisPhase ⁻¹' C∧b∈R.axisPhase ⁻¹' C∧
      Disjoint (R.axisPhase ⁻¹' C) (Ioo a b)∧x∈Ioo a b∧y∈Ioo a b:=by
  have hCont:Continuous R.axisPhase:=continuous_exp.comp ((continuous_ofReal.comp R.bc).mul continuous_const)
  obtain ⟨q,hq⟩:=hCn
  obtain ⟨z,hz⟩:=R.axisPhase_onto_sphere (hUnit q hq)
  exact actual_common_consecutive_interval (hC.preimage hCont) ⟨z,show R.axisPhase z∈C from hz.symm ▸ hq⟩
    (fun x hx n=>by change R.axisPhase (x+n)∈C;rw [R.axisPhase_period];exact hx) hFree

/-- A genuine small landed access folded back to the same physical
point lifts to a full proper lower-lower path with prescribed exact
initial real mark. Both ordinary phases of the actual physical
access (fine and coarse) are retained. -/
theorem actual_folded_access_with_prescribed_mark {K O Y:Set ℂ}{φ θ P:ℂ→ℂ}{h:ℝ}
    (E:ExteriorPair K φ θ)(hK:IsCompact K)(hKn:K.Nonempty)
    (hO:IsOpen O)(hOs:IsSimplyConnected O)(hOb:IsBounded O)(hKO:K⊆O)
    (hYK:Y⊆Kᶜ)(hOY:O\K⊆Y)(B:UniversalEnd Y (𝓝ˢ K) θ P h)(R:ReflectedOrdinaryEnd θ P h)
    {γ:ℝ→ℂ}(hγ:Continuous γ)(hγ0:γ 0∈K)(hγout:∀t∈Ioc 0 1,γ t∈Kᶜ)
    (x:ℝ)(hFine:Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase x)))
    {ξ:ℂ→ℂ}{q:ℂ}(hCoarse:Tendsto (ξ∘γ) (𝓝[>] (0:ℝ)) (𝓝 q)):
    ∃β:ProperIdealPath h 0 0 univ univ,(β.path 0).re=x∧
      Tendsto (ξ∘P∘(actualProperPath β).extend) (𝓝[>] (0:ℝ)) (𝓝 q):=by
  obtain ⟨r,hr,hrO⟩:=Metric.mem_nhds_iff.mp (hγ.continuousAt.tendsto.eventually (hO.mem_nhds (hKO hγ0)))
  let s:=min r 1/2
  have hs:0<s:=half_pos (lt_min hr one_pos)
  have hsr:s<r:=(half_lt_self (lt_min hr one_pos)).trans_le (min_le_left _ _)
  have hs1:s≤1:=(half_le_self (lt_min hr one_pos).le).trans (min_le_right _ _)
  let u:ℝ→ℝ:=fun t=>s*min t (1-t)
  let g:=γ∘u
  have hUc:Continuous u:=by dsimp[u];fun_prop
  have hU(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):u t∈Ioc (0:ℝ) s:=by
    dsimp[u]
    exact ⟨mul_pos hs (lt_min ht.1 (sub_pos.mpr ht.2)),
      mul_le_of_le_one_right hs.le ((min_le_left _ _).trans ht.2.le)⟩
  have hG:MapsTo g (Ioo 0 1) (O\K):=by
    intro t ht
    have hu:=hU t ht
    refine ⟨hrO (mem_ball.mpr ?_),hγout _ ⟨hu.1,hu.2.trans hs1⟩⟩
    rw [Real.dist_eq,sub_zero,abs_of_pos hu.1]
    exact hu.2.trans_lt hsr
  have hU0:Tendsto u (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [u] using (hUc.continuousAt (x:=(0:ℝ))).tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht;exact (hU t ht).1
  have hU1:Tendsto u (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [u] using (hUc.continuousAt (x:=(1:ℝ))).tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht;exact (hU t ht).1
  obtain ⟨β,hβx,_,hβ⟩:=actual_local_path_global_pin E hK hKn hO hOs hOb hKO hYK hOY B R
    (hγ.comp hUc).continuousOn hG x (R.axisPhase_norm _) (hFine.comp hU0) (hFine.comp hU1)
  refine ⟨β,hβx,?_⟩
  refine (hCoarse.comp hU0).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  change ξ (g t)=ξ (P ((actualProperPath β).extend t))
  rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
  change ξ (g t)=ξ (P (β.path ⟨t,ht.1.le,ht.2.le⟩))
  exact congrArg ξ (hβ ⟨t,ht.1.le,ht.2.le⟩ ht).symm

/-- Exact old-side phase of a true physical fan-tip bounding ray.
No selected coarse tip interval is supplied: it is forced by the
original real fine side adjacent to the NEW tip mark and by every
old landed ray's actual ordinary phase. -/
theorem actual_AL_fan_tip_same_coarse_side {m:ℕ}{K A O Y Z:Set ℂ}
    (hK:IsCompact K)(hKn:K.Nonempty)(hA:IsCompact A)(hKA:K⊆A)
    (hO:IsOpen O)(hOs:IsSimplyConnected O)(hOb:IsBounded O)(hAO:A⊆O)
    (hYK:Y⊆Kᶜ)(hZA:Z⊆Aᶜ)(hZY:Z⊆Y)(hOY:O\K⊆Y)(hOZ:O\A⊆Z)
    {φ θ ψ ξ P Q:ℂ→ℂ}{h k:ℝ}
    (EC:ExteriorPair K φ θ)(EF:ExteriorPair A ψ ξ)
    (C:UniversalEnd Y (𝓝ˢ K) θ Q k)(F:UniversalEnd Z (𝓝ˢ A) ξ P h)
    (RC:ReflectedOrdinaryEnd θ Q k)(RF:ReflectedOrdinaryEnd ξ P h)
    (γ:Fin m→ℝ→ℂ)(γc:∀i,Continuous (γ i))(γzero:∀i,γ i 0∈K)
    (γone:∀i,γ i 1∈frontier O)(γmap:∀i,MapsTo (γ i) (Ioo 0 1) (O\A))
    (γout:∀i,∀t∈Ioc (0:ℝ) 1,γ i t∉A)(γinj:∀i,InjOn (γ i) (Ioo 0 1))
    (q q':Fin m→ℂ)(hq:∀i,‖q i‖=1)(hq':∀i,‖q' i‖=1)
    (hFine:∀i,Tendsto (ξ∘γ i) (𝓝[>] (0:ℝ)) (𝓝 (q i)))
    (hCoarse:∀i,Tendsto (θ∘γ i) (𝓝[>] (0:ℝ)) (𝓝 (q' i)))
    (hDistinct:Injective q)(MF MC:Set ℂ)(hFineMark:∀i,q i∈MF)(hCoarseMark:MC⊆range q')
    {l u a b x r:ℝ}
    (hS:Disjoint (RF.axisPhase ⁻¹' MF) (Ioo l u))
    (hC:a∈RC.axisPhase ⁻¹' MC∧b∈RC.axisPhase ⁻¹' MC∧Disjoint (RC.axisPhase ⁻¹' MC) (Ioo a b))
    {e:ℝ}{J L:Set ℝ}(α:ProperIdealPath h 0 e J L)
    (hα:(α.path 0).re∈Ioo l u)(hr:r=l∨r=u)(hx:x∈Ioo a b)
    (hOld:Tendsto (θ∘P∘(actualProperPath α).extend) (𝓝[>] (0:ℝ)) (𝓝 (RC.axisPhase x)))
    {tip:ℝ→ℂ}(htip:Continuous tip)(htip0:tip 0∈K)
    (htipOut:∀t∈Ioc (0:ℝ) 1,tip t∈Aᶜ)(htipNe:∀i,tip 0≠γ i 0)
    (htipF:Tendsto (ξ∘tip) (𝓝[>] (0:ℝ)) (𝓝 (RF.axisPhase r))):
    ∃ρ:ℂ,‖ρ‖=1∧Tendsto (θ∘tip) (𝓝[>] (0:ℝ)) (𝓝 ρ)∧ρ∈RC.axisPhase '' Ioo a b:=by
  have htipOutK:∀t∈Ioc (0:ℝ) 1,tip t∈Kᶜ:=fun t ht h=>htipOut t ht (hKA h)
  have hγK(i:Fin m):∀t∈Ioc (0:ℝ) 1,γ i t∈Kᶜ:=fun t ht h=>γout i t ht (hKA h)
  obtain ⟨ρ,hρ,hρL,_⟩:=actual_landed_arc_direction EC hK htip htip0 htipOutK
  have hρM:ρ∉MC:=by
    intro he
    obtain ⟨i,hi⟩:=hCoarseMark he
    exact actual_landed_arcs_distinct_direction EC htip (γc i) htipOutK (hγK i) hρ (hq' i) hρL (hCoarse i)
      (htipNe i) hK hi.symm
  have hTipN:RF.axisPhase r∉range q:=by
    rintro ⟨i,hi⟩
    exact actual_landed_arcs_distinct_direction EF htip (γc i) htipOut (γout i) (RF.axisPhase_norm _) (hq i)
      htipF (hFine i) (htipNe i) hA hi.symm
  have hFree:Disjoint (RF.axisPhase ⁻¹' (range q)) (Icc (min (α.path 0).re r) (max (α.path 0).re r)):=by
    rw [disjoint_left]
    intro z hz hSeg
    by_cases h:z=r
    · exact hTipN (h ▸ hz)
    · have hZ:z∈Ioo l u:=by
        rcases hr with he|he
        · rw [he,min_eq_right hα.1.le,max_eq_left hα.1.le] at hSeg
          exact ⟨lt_of_le_of_ne hSeg.1 (fun hh=>h (hh.symm.trans he.symm)),hSeg.2.trans_lt hα.2⟩
        · rw [he,min_eq_left hα.2.le,max_eq_right hα.2.le] at hSeg
          exact ⟨hα.1.trans_le hSeg.1,lt_of_le_of_ne hSeg.2 (fun hh=>h (hh.trans he.symm))⟩
      obtain ⟨i,hi⟩:=hz
      exact disjoint_left.mp hS (show RF.axisPhase z∈MF from hi ▸ hFineMark i) hZ
  have hCn:(range q).Nonempty:=by
    obtain ⟨i,hi⟩:=hCoarseMark hC.1
    exact ⟨q i,mem_range_self _⟩
  obtain ⟨l',u',hl',hu',hI,hI₀,hI₁⟩:=actual_unit_mark_common_interval RF (finite_range q).isClosed hCn
    (fun w hw=>by obtain ⟨i,rfl⟩:=hw;exact hq i) hFree
  have hMCfin:MC.Finite:=(finite_range q').subset hCoarseMark
  have hMCn:MC.Nonempty:=⟨RC.axisPhase a,hC.1⟩
  have hMCunit(w:ℂ)(hw:w∈MC):‖w‖=1:=by obtain ⟨i,rfl⟩:=hCoarseMark hw;exact hq' i
  have hSide(z:ℝ)(hz:z∉RC.axisPhase ⁻¹' MC):
      ∃v w:ℝ,z∈Ioo v w∧v∈RC.axisPhase ⁻¹' MC∧w∈RC.axisPhase ⁻¹' MC∧Disjoint (RC.axisPhase ⁻¹' MC) (Ioo v w):=by
    have hDis:Disjoint (RC.axisPhase ⁻¹' MC) (Icc (min z z) (max z z)):=by simp only [min_self,max_self,Icc_self];exact disjoint_singleton_right.mpr hz
    obtain ⟨v,w,hv,hw,hFree,hzw,_⟩:=actual_unit_mark_common_interval RC hMCfin.isClosed hMCn hMCunit hDis
    exact ⟨v,w,hzw,hv,hw,hFree⟩
  obtain ⟨β,hβR,hβL⟩:=actual_folded_access_with_prescribed_mark EF hA (hKn.mono hKA) hO hOs hOb hAO
    hZA hOZ F RF htip (hKA htip0) htipOut r htipF hρL
  have hβ:(β.path 0).re∈Ioo l' u':=hβR.symm ▸ hI₁
  have hP:=actual_AL_periodic_prefix_same_side hK hKn hA hKA hO hOs hOb hAO hYK hZA hZY hOY hOZ
    EC EF C F RC RF γ γc γzero γone γmap γout γinj q q' hq hq' hFine hCoarse hDistinct (range q) MC
    (fun i=>mem_range_self i) hCoarseMark ⟨hl',hu',hI⟩ hC hSide α β hI₀ hβ hx hρ hρM hOld hβL
  exact ⟨ρ,hρ,hρL,hP⟩

end GeneralMultibrot.ActualALFanTipCoarseSide
