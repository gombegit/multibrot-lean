/- A genuine periodic external ray orbit has an ordered lift and an
exact reduced rational rotation marker; neither the marker nor the
number of turns is an input. -/
module
public import GeneralMultibrot.ActualGlobalPLY
public import GeneralMultibrot.FiniteCircularOrderLift
public import GeneralMultibrot.ActualSatellitePortraitCard

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.UnboundedPLYActualRays GeneralMultibrot.FiniteCircularOrderLift
namespace GeneralMultibrot.ActualOrderedReturnRayOrbit
set_option maxHeartbeats 2500000

theorem phaseAngle_fract (x:ℝ):phaseAngle (Int.fract x)=phaseAngle x := by
  apply phaseAngle_eq_iff.mpr
  refine ⟨-⌊x⌋,?_⟩
  unfold Int.fract
  push_cast
  ring

/-- Every cyclic orbit of incident periodic rays at a noncritical
fixed return has a complete sorted integer-deck lift; the actual
analytic order determines a coprime rotation step. -/
theorem actual_ordered_return_orbit {d n q:ℕ} (hd:2≤d) (hq:0<q)
    {c b:ℂ} (hc:c∈multibrotSet d) (hFix:orbitPoint d c b n=b)
    (hμ:cycleMultiplier d c b n≠0) {A:ℝ} (hA:A∈landingAngles d hd c b)
    (hMin:Function.minimalPeriod (fun u:ℂ=>u^(d^n)) (phaseAngle A)=q) :
    ∃ a:ℤ,∃θ:ℤ→ℝ,IsCoprime a (q:ℤ) ∧ Angles d n q a θ ∧
      (∀j,θ j∈landingAngles d hd c b) ∧
      (∀j,∃i:Fin q,phaseAngle (θ j)=(phaseAngle A)^(d^(n*i.val))) := by
  classical
  let g:ℂ→ℂ:=fun u=>u^(d^n)
  let u:=phaseAngle A
  change Function.minimalPeriod g u=q at hMin
  have hPre:IsPeriodicPt g q u := by
    rw [←hMin]
    exact Function.iterate_minimalPeriod
  let v:Fin q→ℝ:=fun i=>Int.fract ((d:ℝ)^(n*i.val)*A)
  have hVPhase (i:Fin q):phaseAngle (v i)=g^[i.val] u := by
    dsimp only [v]
    rw [phaseAngle_fract,show (d:ℝ)^(n*i.val)=((d^(n*i.val):ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
    simp only [g,u,iterate_phase_power,←pow_mul]
  have hVI:Injective v := by
    intro i j h
    have he:g^[i.val] u=g^[j.val] u := by rw [←hVPhase,←hVPhase,h]
    have hh:Set.InjOn (fun k:ℕ=>g^[k] u) (Iio (Function.minimalPeriod g u)):=
      Function.iterate_injOn_Iio_minimalPeriod
    rw [hMin] at hh
    exact Fin.ext (hh i.isLt j.isLt he)
  let S:Finset ℝ:=Finset.univ.image v
  have hCard:S.card=q := by dsimp only [S];rw [Finset.card_image_of_injective _ hVI,Finset.card_univ,Fintype.card_fin]
  have hBound (x:ℝ)(hx:x∈S):x∈Ico (0:ℝ) 1 := by
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  obtain ⟨θ,hMono,hPer,hRange⟩:=exists_sorted_deck_lift S hq hCard hBound
  have hPer1(j:ℤ):θ (j+(q:ℤ))=θ j+1 := by simpa using hPer j 1
  have hPhase(j:ℤ):∃i:Fin q,phaseAngle (θ j)=g^[i.val] u := by
    have hJ:θ j∈deckSet S:=hRange ▸ mem_range_self j
    obtain ⟨y,hy,k,hk⟩:=hJ
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hy
    exact ⟨i,by rw [hk,phaseAngle_add_int,hVPhase]⟩
  have hOrbitRange(x:ℝ)(i:Fin q)(hi:phaseAngle x=g^[i.val] u):∃j:ℤ,θ j=x := by
    rw [←hVPhase] at hi
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.mp hi
    have hx:x∈deckSet S:=⟨v i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,k,hk⟩
    rw [←hRange] at hx
    exact hx
  have hLand(j:ℤ):θ j∈landingAngles d hd c b := by
    obtain ⟨i,hi⟩:=hPhase j
    have he:=phase_lands_iterate hd hc hA (n*i.val)
    have hIt:orbitPoint d c b (n*i.val)=b := (show IsPeriodicPt (criticalIter d c) n b from hFix).mul_const i.val
    rw [hIt] at he
    have hE:phaseAngle ((d:ℝ)^(n*i.val)*A)=g^[i.val] u := by
      rw [←hVPhase];dsimp only [v];rw [phaseAngle_fract]
    change Tendsto _ _ _ at he
    change Tendsto (GeneralMultibrot.DynamicalRays.rayPt
      (fun p=>GeneralMultibrot.ActualDynamicalBoettcher.globalChi d hd p.1 p.2)
      c (phaseAngle (θ j))) (𝓝[>] 0) (𝓝 b)
    rw [hi,←hE]
    exact he
  obtain ⟨H,hH,hHM,hHP⟩:=exists_actual_order_lift hd hc hFix hμ
  have hHPhase(x:ℝ)(hx:x∈landingAngles d hd c b):phaseAngle (H x)=g (phaseAngle x) := by
    obtain ⟨_,k,hk⟩:=hH x hx
    rw [hk,phaseAngle_add_int,show (d:ℝ)^n=((d^n:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
  have hJExist(j:ℤ):∃k:ℤ,θ k=H (θ j) := by
    obtain ⟨i,hi⟩:=hPhase j
    refine hOrbitRange _ ⟨(i.val+1)%q,Nat.mod_lt _ hq⟩ ?_
    rw [hHPhase _ (hLand j),hi,hPre.iterate_mod_apply,Function.iterate_succ_apply']
  choose J hJ using hJExist
  have hJM:StrictMono J := by
    intro j k hjk
    apply hMono.lt_iff_lt.mp
    rw [hJ,hJ]
    exact hHM (hLand j) (hLand k) (hMono hjk)
  have hJP(j:ℤ):J (j+(q:ℤ))=J j+q := by
    apply hMono.injective
    rw [hJ,hPer1,hPer1,hJ]
    exact_mod_cast hHP (θ j) (hLand j) 1
  let a:=J 0
  have hTranslation(j:ℤ):J j=j+a:=int_lift_is_translation hq hJM hJP j
  have hEq(j:ℤ):H (θ j)=θ (j+a):=by rw [←hTranslation,hJ]
  have hG(j:ℤ):g (phaseAngle (θ j))=phaseAngle (θ (j+a)):=by rw [←hHPhase _ (hLand j),hEq]
  have hAng:Angles d n q a θ := ⟨hPer1,hMono,fun j=>by
    rw [show (d:ℝ)^n=((d^n:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
    exact hG j⟩
  obtain ⟨i0,hi0⟩:=hPhase 0
  obtain ⟨i1,hi1⟩:=hPhase 1
  let t:=i1.val+q-i0.val
  have hT:t+i0.val=i1.val+q:=by dsimp [t];have h:=i0.isLt;omega
  have hReach:g^[t] (phaseAngle (θ 0))=phaseAngle (θ 1) := by
    rw [hi0,hi1,←Function.iterate_add_apply,hT,Function.iterate_add_apply,hPre]
  have hStep(k:ℕ):phaseAngle (θ ((k:ℤ)*a))=g^[k] (phaseAngle (θ 0)):=by
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [show ((k+1:ℕ):ℤ)*a=(k:ℤ)*a+a by push_cast;ring,←hG,ih,
        Function.iterate_succ_apply']
  have he:phaseAngle (θ ((t:ℤ)*a))=phaseAngle (θ 1):=(hStep t).trans hReach
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.mp he
  have hIndex:(t:ℤ)*a=1+k*(q:ℤ):=hMono.injective (by rw [hk,hPer])
  have hcop:IsCoprime a (q:ℤ):=⟨(t:ℤ),-k,by linarith⟩
  refine ⟨a,θ,hcop,hAng,hLand,?_⟩
  intro j
  obtain ⟨i,hi⟩:=hPhase j
  refine ⟨i,?_⟩
  simpa only [g,u,iterate_phase_power,←pow_mul] using hi

end GeneralMultibrot.ActualOrderedReturnRayOrbit
