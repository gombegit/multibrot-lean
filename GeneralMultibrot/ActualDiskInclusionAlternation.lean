/-
Private general-degree Multibrot. Inclusion of a genuine star disk
into a chosen universal-cover disk preserves alternation of its true
ideal flower marks whenever their full within-disk end limits are
identified. The proof maps disjoint ordinary polar paths, so does
not presume a boundary extension for the complete star disk.
-/
module
public import GeneralMultibrot.ActualLinkedCircleWidth

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualPhaseAdjacencyCore GeneralMultibrot.ActualDiskMarkedWidth
open GeneralMultibrot.ActualStarDiskCrossing
noncomputable section
namespace GeneralMultibrot.ActualDiskInclusionAlternation
set_option maxHeartbeats 1900000

def inwardRadius (t:ℝ):ℝ:=1-t*(1-t)/2

def polarChord (A B t:ℝ):ℂ:=(inwardRadius t:ℂ)*phaseAngle (A+(B-A)*t)

theorem inwardRadius_bounds {t:ℝ}(ht:t∈Ioo 0 1):0 < inwardRadius t∧inwardRadius t < 1 := by
  have h:t*(1-t)>0:=mul_pos ht.1 (sub_pos.2 ht.2)
  have h':t*(1-t)≤1:=by nlinarith [mul_nonneg ht.1.le ht.1.le]
  dsimp [inwardRadius]
  constructor <;> linarith

theorem polarChord_continuous (A B:ℝ):Continuous (polarChord A B) := by
  unfold polarChord inwardRadius phaseAngle;fun_prop

theorem polarChord_zero (A B:ℝ):polarChord A B 0=phaseAngle A:=by simp [polarChord,inwardRadius]
theorem polarChord_one (A B:ℝ):polarChord A B 1=phaseAngle B:=by simp [polarChord,inwardRadius]

theorem polarChord_disk (A B:ℝ){t:ℝ}(ht:t∈Ioo 0 1):polarChord A B t∈disk := by
  obtain ⟨hr,hR⟩:=inwardRadius_bounds ht
  exact mem_ball_zero_iff.2 (by rw [polarChord,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hr,norm_phaseAngle,mul_one];exact hR)

theorem polarChord_phase_inj {A B:ℝ}(hAB:A<B)(hB1:B<A+1):
    InjOn (polarChord A B) (Ioo 0 1) := by
  intro s hs t ht he
  obtain ⟨hrs,_⟩:=inwardRadius_bounds hs
  obtain ⟨hrt,_⟩:=inwardRadius_bounds ht
  have hRad:inwardRadius s=inwardRadius t:=by
    have hn:=congrArg norm he
    rw [polarChord,polarChord,norm_mul,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hrs,abs_of_pos hrt,norm_phaseAngle,norm_phaseAngle,mul_one,mul_one] at hn
    exact hn
  have hph:phaseAngle (A+(B-A)*s)=phaseAngle (A+(B-A)*t):=by
    unfold polarChord at he
    rw [←hRad] at he
    exact mul_left_cancel₀ (ofReal_ne_zero.2 hrs.ne') he
  have hBpos:0<B-A:=sub_pos.2 hAB
  have hsA:A≤A+(B-A)*s:=by linarith [mul_nonneg hBpos.le hs.1.le]
  have htA:A≤A+(B-A)*t:=by linarith [mul_nonneg hBpos.le ht.1.le]
  have hsB:A+(B-A)*s<A+1:=by nlinarith [mul_lt_mul_of_pos_left hs.2 hBpos]
  have htB:A+(B-A)*t<A+1:=by nlinarith [mul_lt_mul_of_pos_left ht.2 hBpos]
  have hE:=phase_eq_of_normalized_turn hsA hsB htA htB hph
  exact mul_left_cancel₀ hBpos.ne' (by linarith : (B-A)*s=(B-A)*t)

theorem polarChord_disjoint {A B C D:ℝ}(hAB:A<B)(hBC:B≤C)(hCD:C<D)(hD1:D≤A+1):
    Disjoint (polarChord A B '' Ioo 0 1) (polarChord C D '' Ioo 0 1) := by
  refine disjoint_left.2 ?_
  rintro z ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
  obtain ⟨hrs,_⟩:=inwardRadius_bounds hs
  obtain ⟨hrt,_⟩:=inwardRadius_bounds ht
  have hRad:inwardRadius t=inwardRadius s:=by
    have hn:=congrArg norm he
    rw [polarChord,polarChord,norm_mul,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hrt,abs_of_pos hrs,norm_phaseAngle,norm_phaseAngle,mul_one,mul_one] at hn
    exact hn
  have hph:phaseAngle (C+(D-C)*t)=phaseAngle (A+(B-A)*s):=by
    unfold polarChord at he
    rw [hRad] at he
    exact mul_left_cancel₀ (ofReal_ne_zero.2 hrs.ne') he
  have hBA:0<B-A:=sub_pos.2 hAB
  have hDC:0<D-C:=sub_pos.2 hCD
  have hsA:A<A+(B-A)*s:=by linarith [mul_pos hBA hs.1]
  have hsB:A+(B-A)*s<B:=by nlinarith [mul_lt_mul_of_pos_left hs.2 hBA]
  have htC:C<C+(D-C)*t:=by linarith [mul_pos hDC ht.1]
  have htD:C+(D-C)*t<D:=by nlinarith [mul_lt_mul_of_pos_left ht.2 hDC]
  exact phaseAngle_ne_of_strict_turn (hsB.trans (hBC.trans_lt htC)) (by linarith) hph.symm

/-- The inclusion sends one ordinary polar path to a genuine proper
simple path between the actual image ideal marks. -/
theorem actual_inclusion_polar_path {g:ℂ→ℂ}(hg:ContinuousOn g disk)(hm:MapsTo g disk disk)(hi:InjOn g disk)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1){a b:ℂ}(ha:‖a‖=1)(hb:‖b‖=1)(hab:a≠b)
    (hLa:Tendsto g (𝓝[disk] (phaseAngle A)) (𝓝 a))
    (hLb:Tendsto g (𝓝[disk] (phaseAngle B)) (𝓝 b)) :
    ∃γ:Path a b,Injective γ∧
      (∀t∈Ioo (0:I) 1,γ t=g (polarChord A B t))∧
      ∀t∈Ioo (0:I) 1,γ t∈disk := by
  let f:=polarChord A B
  have hf:ContinuousOn (g∘f) (Ioo 0 1):=hg.comp (polarChord_continuous A B).continuousOn
    (fun t ht=>polarChord_disk A B ht)
  have h0:Tendsto f (𝓝[>] (0:ℝ)) (𝓝[disk] (phaseAngle A)):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) (fun t ht=>polarChord_disk A B ht)⟩
    rw [←polarChord_zero A B]
    exact (polarChord_continuous A B).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1:Tendsto f (𝓝[<] (1:ℝ)) (𝓝[disk] (phaseAngle B)):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,Filter.mem_of_superset (Ioo_mem_nhdsLT one_pos) (fun t ht=>polarChord_disk A B ht)⟩
    rw [←polarChord_one A B]
    exact (polarChord_continuous A B).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let γ:=Path.ofContinuousOnIoo zero_lt_one hf (hLa.comp h0) (hLb.comp h1)
  have hVal(t:I)(ht:t∈Ioo (0:I) 1):γ t=g (f t):=by
    rw [Path.ofContinuousOnIoo_apply_of_mem_Ioo _ _ _ _ ht]
    congr 1
    simp [AffineMap.lineMap_apply_ring]
  have hMem(t:I)(ht:t∈Ioo (0:I) 1):γ t∈disk:=by
    rw [hVal t ht]
    exact hm (polarChord_disk A B ht)
  have hInj:InjOn γ (Ioo (0:I) 1):=by
    intro s hs t ht he
    rw [hVal s hs,hVal t ht] at he
    exact Subtype.ext (polarChord_phase_inj hAB hB1 hs ht (hi (polarChord_disk A B hs) (polarChord_disk A B ht) he))
  have hNo0:γ 0∉disk:=by rw [γ.source];exact fun h=>not_lt_of_ge ha.ge (mem_ball_zero_iff.1 h)
  have hNo1:γ 1∉disk:=by rw [γ.target];exact fun h=>not_lt_of_ge hb.ge (mem_ball_zero_iff.1 h)
  refine ⟨γ,?_,hVal,hMem⟩
  intro s t he
  rcases TauCeti.eq_or_eq_endpoints_of_notMem_of_forall_mem_Ioo hNo0 hNo1 hMem hInj
    ⟨unitInterval.nonneg s,unitInterval.le_one s⟩ ⟨unitInterval.nonneg t,unitInterval.le_one t⟩ he with h|⟨hs,ht⟩|⟨hs,ht⟩
  · exact h
  · rw [hs,ht,γ.source,γ.target] at he;exact (hab he).elim
  · rw [hs,ht,γ.source,γ.target] at he;exact (hab he.symm).elim

/-- Consecutive local pairs give proper disjoint image paths. -/
theorem actual_inclusion_adjacent_paths {g:ℂ→ℂ}(hg:ContinuousOn g disk)(hm:MapsTo g disk disk)(hi:InjOn g disk)
    {A B C D:ℝ}(hAB:A<B)(hBC:B<C)(hCD:C<D)(hD1:D<A+1)
    {a b c d:ℂ}(ha:‖a‖=1)(hb:‖b‖=1)(hc:‖c‖=1)(hd:‖d‖=1)(hab:a≠b)(hcd:c≠d)
    (hLa:Tendsto g (𝓝[disk] (phaseAngle A)) (𝓝 a))
    (hLb:Tendsto g (𝓝[disk] (phaseAngle B)) (𝓝 b))
    (hLc:Tendsto g (𝓝[disk] (phaseAngle C)) (𝓝 c))
    (hLd:Tendsto g (𝓝[disk] (phaseAngle D)) (𝓝 d)) :
    ∃γ:Path a b,∃η:Path c d,Injective γ∧Injective η∧
      (∀t∈Ioo (0:I) 1,γ t∈disk)∧(∀t∈Ioo (0:I) 1,η t∈disk)∧
      ∀s∈Ioo (0:I) 1,∀t∈Ioo (0:I) 1,γ s≠η t := by
  obtain ⟨γ,hγ,hγF,hγM⟩:=actual_inclusion_polar_path hg hm hi hAB (by linarith) ha hb hab hLa hLb
  obtain ⟨η,hη,hηF,hηM⟩:=actual_inclusion_polar_path hg hm hi hCD (by linarith) hc hd hcd hLc hLd
  refine ⟨γ,η,hγ,hη,hγM,hηM,?_⟩
  intro s hs t ht he
  rw [hγF s hs,hηF t ht] at he
  have hEq:=hi (polarChord_disk A B hs) (polarChord_disk C D ht) he
  exact disjoint_left.1 (polarChord_disjoint hAB hBC.le hCD hD1.le) ⟨s,hs,rfl⟩ ⟨t,ht,hEq.symm⟩

/-- A holomorphic inclusion need not extend to the entire boundary:
full limits at these four actual marked ideal points suffice to retain
the true global alternating order (assuming distinct image marks). -/
theorem actual_inclusion_preserves_alternation {g:ℂ→ℂ}(hg:ContinuousOn g disk)(hm:MapsTo g disk disk)(hi:InjOn g disk)
    {A B C D:ℝ}(hAB:A<B)(hBC:B<C)(hCD:C<D)(hD1:D<A+1)
    {a b c d:ℂ}(ha:‖a‖=1)(hb:‖b‖=1)(hc:‖c‖=1)(hd:‖d‖=1)
    (hab:a≠b)(hac:a≠c)(had:a≠d)(hbc:b≠c)(hbd:b≠d)(hcd:c≠d)
    (hLa:Tendsto g (𝓝[disk] (phaseAngle A)) (𝓝 a))
    (hLb:Tendsto g (𝓝[disk] (phaseAngle B)) (𝓝 b))
    (hLc:Tendsto g (𝓝[disk] (phaseAngle C)) (𝓝 c))
    (hLd:Tendsto g (𝓝[disk] (phaseAngle D)) (𝓝 d)) :
    ∃ α β γ δ:ℝ,phaseAngle α=a∧phaseAngle β=b∧phaseAngle γ=c∧phaseAngle δ=d∧
      α<β∧α<γ∧α<δ∧β<α+1∧γ<α+1∧δ<α+1∧((β<γ∧γ<δ)∨(δ<γ∧γ<β)) := by
  obtain ⟨P,Q,hP,hQ,hPM,hQM,hPQ⟩:=actual_inclusion_adjacent_paths hg hm hi hAB hBC hCD hD1 ha hb hc hd hab hcd hLa hLb hLc hLd
  have hA1:phaseAngle (A+1)=phaseAngle A:=by simpa only [Int.cast_one] using phaseAngle_add_int A (1:ℤ)
  obtain ⟨R,S,hR,hS,hRM,hSM,hRS⟩:=actual_inclusion_adjacent_paths hg hm hi hBC hCD hD1 (by linarith)
    hb hc hd ha hbc had.symm hLb hLc hLd (hA1.symm ▸ hLa)
  obtain ⟨α,hα⟩:=exists_real_angle ha
  have normTurn {z:ℂ}(hz:‖z‖=1)(hne:a≠z):∃t:ℝ,α<t∧t<α+1∧phaseAngle t=z:=by
    obtain ⟨t,ht⟩:=exists_real_angle hz
    obtain ⟨k,hk,hk1⟩:=normalize_angle_interval α t
    have he:phaseAngle (t+(k:ℝ))=z:=(phaseAngle_add_int t k).trans ht
    exact ⟨_,lt_of_le_of_ne hk (fun e=>hne (hα.symm.trans ((congrArg phaseAngle e).trans he))),hk1,he⟩
  obtain ⟨β,hαβ,hβ1,hβ⟩:=normTurn hb hab
  obtain ⟨γ,hαγ,hγ1,hγ⟩:=normTurn hc hac
  obtain ⟨δ,hαδ,hδ1,hδ⟩:=normTurn hd had
  have hβγ:β≠γ:=fun he=>hbc (hβ.symm.trans ((congrArg phaseAngle he).trans hγ))
  have hβδ:β≠δ:=fun he=>hbd (hβ.symm.trans ((congrArg phaseAngle he).trans hδ))
  have hγδ:γ≠δ:=fun he=>hcd (hγ.symm.trans ((congrArg phaseAngle he).trans hδ))
  subst a;subst b;subst c;subst d
  have hNoβ:¬((γ<β∧β<δ)∨(δ<β∧β<γ)):=by
    intro h
    obtain ⟨s,hs,t,ht,he⟩:=actual_disk_alternating_crosscut_intersection_either hαγ hαβ hαδ hγ1 hβ1 hδ1 h P Q hP hPM hQM
    exact hPQ s hs t ht he
  have hSym(t:I)(ht:t∈Ioo (0:I) 1):σ t∈Ioo (0:I) 1:=by
    change (0:ℝ)<1-(t:ℝ)∧1-(t:ℝ)<1
    have h0:(0:ℝ)<(t:ℝ):=ht.1
    have h1:(t:ℝ)<1:=ht.2
    exact ⟨by linarith,by linarith⟩
  have hNoδ:¬((β<δ∧δ<γ)∨(γ<δ∧δ<β)):=by
    intro h
    obtain ⟨s,hs,t,ht,he⟩:=actual_disk_alternating_crosscut_intersection_either hαβ hαδ hαγ hβ1 hδ1 hγ1 h S.symm R
      (hS.comp unitInterval.symm_bijective.injective) (fun s hs=>hSM _ (hSym s hs)) hRM
    exact hRS t ht (σ s) (hSym s hs) he.symm
  refine ⟨α,β,γ,δ,rfl,rfl,rfl,rfl,hαβ,hαγ,hαδ,hβ1,hγ1,hδ1,?_⟩
  rcases lt_or_gt_of_ne hβγ with h|h <;> rcases lt_or_gt_of_ne hγδ with h'|h' <;> rcases lt_or_gt_of_ne hβδ with hh|hh
  · exact Or.inl ⟨h,h'⟩
  · linarith
  · exact (hNoδ (Or.inl ⟨hh,h'⟩)).elim
  · exact (hNoβ (Or.inr ⟨hh,h⟩)).elim
  · exact (hNoβ (Or.inl ⟨h,hh⟩)).elim
  · exact (hNoδ (Or.inr ⟨h',hh⟩)).elim
  · linarith
  · exact Or.inr ⟨h',h⟩

end GeneralMultibrot.ActualDiskInclusionAlternation
