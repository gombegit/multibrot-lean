/-
Actual fixed-point portrait transitivity, all degrees. Two distinct
consecutive large angular gaps would violate genuine unlinking after a
1/d rotation. Under the true cyclic order lift each small gap grows
exactly by d until it meets the unique large gap. Hence every gap orbit,
and thus every landed phase orbit, is the same cycle.
-/
module
public import GeneralMultibrot.ActualCharacteristicGapWidth
public import GeneralMultibrot.ExpandingLiftFiniteFibers

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.DegreeOneCyclicPeriod GeneralMultibrot.ExpandingLiftFiniteFibers
noncomputable section
namespace GeneralMultibrot.ActualFixedPortraitTransitive
set_option maxHeartbeats 2200000

def NextGap (Θ:Set ℝ) (a b:ℝ) : Prop :=
  a∈Θ ∧ b∈Θ ∧ a<b ∧ b≤a+1 ∧ ∀ z∈Θ,z∉Ioo a b

theorem nextGap_shift {Θ:Set ℝ} (hShift:∀x∈Θ,∀k:ℤ,x+k∈Θ) {a b:ℝ}
    (h:NextGap Θ a b) (k:ℤ) : NextGap Θ (a+k) (b+k) := by
  refine ⟨hShift a h.1 k,hShift b h.2.1 k,by linarith [h.2.2.1],by linarith [h.2.2.2.1],?_⟩
  intro z hz hzb
  have hz':z+(-k:ℤ)∈Θ := hShift z hz (-k)
  exact h.2.2.2.2 _ hz' ⟨by push_cast at *;linarith [hzb.1],by push_cast at *;linarith [hzb.2]⟩

theorem nextGap_map {Θ:Set ℝ} {H:ℝ→ℝ} (hMap:MapsTo H Θ Θ) (hMono:StrictMonoOn H Θ)
    (hShift:∀x∈Θ,∀k:ℤ,x+k∈Θ) (hAdd:∀x∈Θ,∀k:ℤ,H (x+k)=H x+k)
    (hSurj:∀z∈Θ,∃w∈Θ,H w=z) {a b:ℝ} (h:NextGap Θ a b) : NextGap Θ (H a) (H b) := by
  have ha1:a+1∈Θ := by simpa using hShift a h.1 (1:ℤ)
  have hH1:H (a+1)=H a+1 := by simpa using hAdd a h.1 (1:ℤ)
  refine ⟨hMap h.1,hMap h.2.1,hMono h.1 h.2.1 h.2.2.1,?_,?_⟩
  · rw [←hH1]
    exact hMono.monotoneOn h.2.1 ha1 h.2.2.2.1
  · intro z hz hzI
    obtain ⟨w,hw,rfl⟩ := hSurj z hz
    have ha:a<w := by
      by_contra! he
      exact not_lt_of_ge (hMono.monotoneOn hw h.1 he) hzI.1
    have hb:w<b := by
      by_contra! he
      exact not_lt_of_ge (hMono.monotoneOn h.2.1 hw he) hzI.2
    exact h.2.2.2.2 w hw ⟨ha,hb⟩

theorem nextGap_small_expands {Θ:Set ℝ} {H:ℝ→ℝ} {d:ℕ} (hd:2≤d)
    (hCong:∀x∈Θ,∃k:ℤ,H x=(d:ℝ)*x+k) {a b:ℝ}
    (h:NextGap Θ a b) (h':NextGap Θ (H a) (H b)) (hs:b-a<1/(d:ℝ)) :
    H b-H a=(d:ℝ)*(b-a) := by
  obtain ⟨k,hk⟩ := hCong a h.1
  obtain ⟨l,hl⟩ := hCong b h.2.1
  have hd0:0<(d:ℝ) := by positivity
  have h0:0<(d:ℝ)*(b-a) := mul_pos hd0 (sub_pos.2 h.2.2.1)
  have h1:(d:ℝ)*(b-a)<1 := by rw [mul_comm]; exact (lt_div_iff₀ hd0).1 hs
  have h0':0<H b-H a := sub_pos.mpr h'.2.2.1
  have h1':H b-H a≤1 := by linarith [h'.2.2.2.1]
  have hInt:H b-H a-(d:ℝ)*(b-a)=(l-k:ℤ) := by rw [hk,hl];push_cast;ring
  have hL:(-1:ℝ)<((l-k:ℤ):ℝ) := by rw [←hInt];linarith
  have hR:((l-k:ℤ):ℝ)<1 := by rw [←hInt];linarith
  have hLi:(-1:ℤ)<l-k := by exact_mod_cast hL
  have hRi:l-k<(1:ℤ) := by exact_mod_cast hR
  have he:l-k=0 := by omega
  rw [he,Int.cast_zero] at hInt
  linarith

/-- Distinct actual consecutive gaps cannot both be at least 1/d.
The equality case is excluded by actual noncritical phase injectivity. -/
theorem actual_big_gap_unique {d:ℕ} (hd:2≤d) {c p:ℂ} (hc:c∈multibrotSet d) (hp:p≠0)
    (hμ:cycleMultiplier d c p 1≠0) {a b x y:ℝ}
    (h:NextGap (landingAngles d hd c p) a b) (h':NextGap (landingAngles d hd c p) x y)
    (hlarge:1/(d:ℝ)≤b-a) (hlarge':1/(d:ℝ)≤y-x) : ∃k:ℤ,x=a+k := by
  let Θ:=landingAngles d hd c p
  have hdR:1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hd0:=zero_lt_one.trans hdR
  have hinv:0<1/(d:ℝ) := div_pos one_pos hd0
  have hinv1:1/(d:ℝ)<1 := (div_lt_one hd0).2 hdR
  have hneGap (s t:ℝ) (hs:s∈Θ) (ht:t∈Θ) : t-s≠1/(d:ℝ) := by
    intro he
    have hst:s<t := by linarith
    have hturn:t<s+1 := by linarith
    have hne:=phaseAngle_ne_of_strict_turn hst hturn
    have he':(d:ℝ)*t=(d:ℝ)*s+1 := by
      have hh:=(eq_div_iff hd0.ne').1 he
      nlinarith
    have hP:(phaseAngle s)^d=(phaseAngle t)^d := by
      rw [←phaseAngle_pow,←phaseAngle_pow,he']
      simpa only [Int.cast_one] using (phaseAngle_add_int ((d:ℝ)*s) 1).symm
    exact hne (landing_power_injective hd (globalChart d hd) hc hμ (norm_phaseAngle s) (norm_phaseAngle t) hs ht (by simpa only [pow_one] using hP))
  have hBig:1/(d:ℝ)<b-a := lt_of_le_of_ne hlarge (Ne.symm (hneGap a b h.1 h.2.1))
  have hBig':1/(d:ℝ)<y-x := lt_of_le_of_ne hlarge' (Ne.symm (hneGap x y h'.1 h'.2.1))
  let k:ℤ:=-⌊x-a⌋
  let X:=x+(k:ℝ)
  let Y:=y+(k:ℝ)
  have hX:a≤X := by dsimp [X,k];push_cast;linarith [Int.floor_le (x-a)]
  have hX1:X<a+1 := by dsimp [X,k];push_cast;linarith [Int.lt_floor_add_one (x-a)]
  have hXY:NextGap Θ X Y := nextGap_shift (fun z hz k=>landingAngles_add_int hz k) h' k
  by_cases he:X=a
  · refine ⟨-k,?_⟩
    dsimp [X] at he
    push_cast;linarith
  have haX:a<X := lt_of_le_of_ne hX (Ne.symm he)
  have hbX:b≤X := by
    by_contra! hbX
    exact h.2.2.2.2 X hXY.1 ⟨haX,hbX⟩
  have ha1:a+1∈Θ := by simpa using landingAngles_add_int h.1 (1:ℤ)
  have hY1:Y≤a+1 := by
    by_contra! hY1
    exact hXY.2.2.2.2 _ ha1 ⟨hX1,hY1⟩
  let p':=phaseAngle (1/(d:ℝ))*p
  have hpp:p≠p' := by
    intro he
    have hh:(1:ℂ)*p=phaseAngle (1/(d:ℝ))*p := by simpa only [one_mul] using he
    have h0:=mul_right_cancel₀ hp hh
    have he0:phaseAngle 0=1 := by simp [phaseAngle]
    rw [←he0] at h0
    exact phaseAngle_ne_of_strict_turn hinv (by simpa using hinv1) h0
  have ha':a+1/(d:ℝ)∈landingAngles d hd c p' := by simpa only [Int.cast_one] using landingAngles_rotate hd hc h.1 (1:ℤ)
  have hx':X+1/(d:ℝ)∈landingAngles d hd c p' := by simpa only [Int.cast_one] using landingAngles_rotate hd hc hXY.1 (1:ℤ)
  have hGapX:1/(d:ℝ)<Y-X := by dsimp [Y,X];linarith
  exact False.elim (actual_unlink_real hd hc hpp h.2.2.1 (hbX.trans_lt hX1) h.1 h.2.1 ha' hx'
    ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩)

/-- A discrete angular lattice supplies a next actual angle in every
nonempty interval of length one beginning at a true angle. -/
theorem nextGap_exists_lattice {Θ:Set ℝ} {den:ℝ} (hden:0<den)
    (hShift:∀x∈Θ,∀k:ℤ,x+k∈Θ) (hLattice:∀x∈Θ,∃k:ℤ,x=(k:ℝ)/den)
    {a:ℝ} (ha:a∈Θ) : ∃ b:ℝ,NextGap Θ a b := by
  classical
  let S:=Θ ∩ Ioc a (a+1)
  let lo:ℤ:=⌊den*a⌋
  let hi:ℤ:=⌈den*(a+1)⌉
  have hFin:S.Finite := ((Finset.finite_toSet (Finset.Icc lo hi)).image (fun k:ℤ=>(k:ℝ)/den)).subset (by
    intro z hz
    obtain ⟨k,hk⟩ := hLattice z hz.1
    have hkz:(k:ℝ)=den*z := by rw [hk];field_simp
    refine ⟨k,?_,hk.symm⟩
    rw [Finset.mem_coe,Finset.mem_Icc]
    have hlo:(lo:ℝ)≤k := by
      rw [hkz]
      exact (Int.floor_le (den*a)).trans (mul_le_mul_of_nonneg_left hz.2.1.le hden.le)
    have hhi:(k:ℝ)≤hi := by
      rw [hkz]
      exact (mul_le_mul_of_nonneg_left hz.2.2 hden.le).trans (Int.le_ceil (den*(a+1)))
    exact ⟨by exact_mod_cast hlo,by exact_mod_cast hhi⟩)
  have hA1:a+1∈Θ := by simpa using hShift a ha 1
  have hNon:S.Nonempty := ⟨a+1,hA1,by constructor <;> linarith⟩
  obtain ⟨b,hb,hmin⟩ := Set.exists_min_image S id hFin hNon
  refine ⟨b,ha,hb.1,hb.2.1,hb.2.2,?_⟩
  intro z hz hzI
  exact not_lt_of_ge (hmin z ⟨hz,hzI.1,hzI.2.le.trans hb.2.2⟩) hzI.2

/-- Every actual exterior ray landing at a noncritical fixed point is
in the same phase orbit, as soon as one such ray is periodic. The proof
also excludes additional irrational or separate cyclic phase orbits. -/
theorem actual_fixed_portrait_transitive {d m:ℕ} (hd:2≤d) (hm:0<m)
    {c p:ℂ} (hc:c∈multibrotSet d) (hp:p≠0) (hFix:criticalIter d c p=p)
    (hμ:cycleMultiplier d c p 1≠0) {A:ℝ}
    (hA:A∈landingAngles d hd c p) (hAP:(phaseAngle A)^(d^m)=phaseAngle A) :
    ∀ B∈landingAngles d hd c p,∃ j:ℕ,phaseAngle B=(phaseAngle A)^(d^j) := by
  let Θ:=landingAngles d hd c p
  obtain ⟨H,hH,hMono,hAdd⟩ := exists_actual_order_lift hd hc (p:=1)
    (show orbitPoint d c p 1=p from hFix) hμ
  have hMap:MapsTo H Θ Θ := fun x hx=>(hH x hx).1
  have hCong:∀x∈Θ,∃k:ℤ,H x=(d:ℝ)*x+k := by
    intro x hx
    simpa only [pow_one] using (hH x hx).2
  have hShift:∀x∈Θ,∀k:ℤ,x+k∈Θ := fun _ hx k=>landingAngles_add_int hx k
  have hD:1<d := by omega
  obtain ⟨k,hk⟩ := iterate_phase_congruence hMap hCong m hA
  have hP:phaseAngle (((d^m:ℕ):ℝ)*A)=phaseAngle A := by rw [phaseAngle_pow,hAP]
  obtain ⟨l,hl⟩ := phaseAngle_eq_iff.1 hP
  let K:ℤ:=k+l
  have hAnchor:H^[m] A=A+(K:ℝ) := by
    rw [hk,show (d:ℝ)^m*A=A+l from by exact_mod_cast hl]
    dsimp [K];push_cast;ring
  have hFixLift:∀x∈Θ,H^[m] x=x+(K:ℝ) := fun x hx=>phase_period_transfer_no_presumed_period hD hMap hMono hShift hAdd hCong hA hx hm hAnchor
  have hSurj:∀z∈Θ,∃w∈Θ,H w=z := by
    intro z hz
    have hz':z+(-K:ℤ)∈Θ := hShift z hz (-K)
    refine ⟨H^[m-1] (z+(-K:ℤ)),hMap.iterate _ hz',?_⟩
    rw [←Function.iterate_succ_apply' H (m-1) (z+(-K:ℤ)),show (m-1).succ=m by omega,hFixLift _ hz']
    push_cast;ring
  let den:ℝ:=(d:ℝ)^m-1
  have hden:0<den := by dsimp [den];exact sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast hD) hm.ne')
  have hLattice:∀x∈Θ,∃j:ℤ,x=(j:ℝ)/den := by
    intro x hx
    obtain ⟨j,hj⟩ := iterate_phase_congruence hMap hCong m hx
    have he:=hFixLift x hx
    rw [hj] at he
    refine ⟨K-j,(eq_div_iff hden.ne').2 ?_⟩
    dsimp [den];push_cast;linear_combination he
  have hStep:∀{x y:ℝ},NextGap Θ x y→NextGap Θ (H x) (H y) :=
    fun hg=>nextGap_map hMap hMono hShift hAdd hSurj hg
  have hStepIter:∀{x y:ℝ},NextGap Θ x y→∀i:ℕ,NextGap Θ (H^[i] x) (H^[i] y) := by
    intro x y hg i
    induction i with
    | zero=>exact hg
    | succ i ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply'];exact hStep ih
  have hBigOrbit:∀{x y:ℝ},NextGap Θ x y→∃i<m,1/(d:ℝ)≤H^[i] y-H^[i] x := by
    intro x y hg
    by_contra! hSmall
    have hGrow:∀i≤m,H^[i] y-H^[i] x=(d:ℝ)^i*(y-x) := by
      intro i
      induction i with
      | zero=>intro _;simp
      | succ i ih=>
        intro hi
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',nextGap_small_expands hd hCong (hStepIter hg i) (hStep (hStepIter hg i)) (hSmall i (by omega)),ih (by omega),pow_succ]
        ring
    have he:=hGrow m le_rfl
    rw [hFixLift _ hg.1,hFixLift _ hg.2.1] at he
    have hgpos:0<y-x := sub_pos.mpr hg.2.2.1
    have hDpow:1<(d:ℝ)^m := by dsimp [den] at hden;linarith
    nlinarith [mul_pos (sub_pos.mpr hDpow) hgpos]
  intro B hB
  obtain ⟨a,hGapA⟩ := nextGap_exists_lattice hden hShift hLattice hA
  obtain ⟨b,hGapB⟩ := nextGap_exists_lattice hden hShift hLattice hB
  obtain ⟨i,hi,hBigA⟩ := hBigOrbit hGapA
  obtain ⟨j,hj,hBigB⟩ := hBigOrbit hGapB
  obtain ⟨v,hv⟩ := actual_big_gap_unique hd hc hp hμ (hStepIter hGapA i) (hStepIter hGapB j) hBigA hBigB
  have he:=congrArg (H^[m-j]) hv
  rw [←Function.iterate_add_apply,Nat.sub_add_cancel hj.le,hFixLift _ hB,
    iterate_shift hMap hAdd (m-j) (hMap.iterate i hA) v,←Function.iterate_add_apply] at he
  let r:=m-j+i
  obtain ⟨w,hw⟩ := iterate_phase_congruence hMap hCong r hA
  change B+(K:ℝ)=H^[r] A+(v:ℝ) at he
  rw [hw] at he
  refine ⟨r,?_⟩
  rw [←phaseAngle_pow]
  apply phaseAngle_eq_iff.2
  refine ⟨w+v-K,?_⟩
  push_cast at *
  linarith

end GeneralMultibrot.ActualFixedPortraitTransitive
