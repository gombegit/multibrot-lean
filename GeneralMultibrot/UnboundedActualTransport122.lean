/- Actual all-degree mark-free buffered disk in a true attracting
satellite phase cycle. The only quantitative input is the stated
moving buffered inverse family / near identity, i.e. source Lem7.3.
All physical basin/mark/first-return hypotheses are proved. -/
module
public import GeneralMultibrot.UnboundedTransport122NotInDisk
public import GeneralMultibrot.UnboundedActualTransportInitialMarks
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedActualTransportMarks GeneralMultibrot.UnboundedActualTransportInitialMarks
open GeneralMultibrot.CriticalValueBlaschkeMotion GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.AttractingBasinImmediate GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedTransport122NotInDisk
open GeneralMultibrot.UnboundedTransport122Defect GeneralMultibrot.UnboundedTransport122Basin
namespace GeneralMultibrot.UnboundedActualTransport122
set_option maxHeartbeats 2400000

/-- A physical phase chart cannot return to the same Fatou
component before the exact attracting cycle period. -/
theorem actual_phase_nonreturn {d n:ℕ}(hd:2≤d){H:Set ℂ}(F:Family d n H)(s:H)
    (i:ℕ){m:ℕ}(hm:0<m)(hmn:m<n):
    ∀b∈ball (0:ℂ) 1,∀ b'∈ball (0:ℂ) 1,
      (criticalIter d (s:ℂ))^[m] (phaseChart F s i b)≠phaseChart F s i b':=by
  intro b hb b' hb' he
  let f:=criticalIter d (s:ℂ)
  let a:=F.a s
  have ha:a∈fatouComponent d s s:=(F.a_spec s).1
  obtain ⟨_,_,_,_,hcI,_,_⟩:=actual_attracting_criticalValue_period hd (F.a_spec s).2.1 (F.a_spec s).2.2
  let A:=fatouComponent d (s:ℂ) (f^[i] (s:ℂ))
  let B:=fatouComponent d (s:ℂ) (f^[m+i] (s:ℂ))
  have hA:f^[i] '' fatouComponent d s s=A:=iterate_image_fatouComponent hd hcI i
  have hB:f^[m+i] '' fatouComponent d s s=B:=iterate_image_fatouComponent hd hcI (m+i)
  have hM:phaseChart F s i b'∈A:=hA ▸ mem_image_of_mem _ ((F.G s).ψbij.mapsTo hb')
  have hMb:phaseChart F s i b'∈B:=by
    rw [←hB,←he,phaseChart,Function.comp_apply,←iterate_add_apply]
    exact mem_image_of_mem _ ((F.G s).ψbij.mapsTo hb)
  have hAB:A=B:=(connectedComponentIn_eq hM).trans (connectedComponentIn_eq hMb).symm
  have hAi:orbitPoint d (s:ℂ) a i∈A:=hA ▸ mem_image_of_mem _ ha
  have hBj:orbitPoint d (s:ℂ) a (m+i)∈A:=hAB.symm ▸ (hB ▸ mem_image_of_mem _ ha)
  have hC:orbitPoint d (s:ℂ) a (m+i)∈fatouComponent d s (orbitPoint d (s:ℂ) a i):=by
    change orbitPoint d (s:ℂ) a (m+i)∈connectedComponentIn (interior (filledJuliaSet d (s:ℂ))) (orbitPoint d (s:ℂ) a i)
    rw [←connectedComponentIn_eq hAi]
    exact hBj
  have haP:ExactPeriodicPoint d (s:ℂ) a n:=(F.a_spec s).2.1
  have hPi:=haP.periodic.iterate i
  have hPj:=haP.periodic.iterate (m+i)
  have hMi:‖cycleMultiplier d (s:ℂ) (orbitPoint d (s:ℂ) a i) n‖<1:=
    (cycleMultiplier_periodic_shift haP.periodic i).symm ▸ (F.a_spec s).2.2
  have hSame:=actual_attracting_return_fixed_unique hd hPi.1 hPi.2 hMi hC hPj.2
  change f^[m+i] a=f^[i] a at hSame
  rw [iterate_add_apply] at hSame
  have hmP:IsPeriodicPt f m (f^[i] a):=hSame
  have hPer:=hmP.minimalPeriod_dvd
  rw [minimalPeriod_apply_iterate (mk_mem_periodicPts haP.1 haP.periodic.2),haP.2] at hPer
  exact (not_le_of_gt hmn) (Nat.le_of_dvd hm hPer)

/-- Source Lem12.2, with exact moving physical inverse charts. No
assumed mark-free property beyond the previously established finite
critical-prefix avoidance of the buffered scale construction. -/
theorem actual_lemma_12_2_from_buffered_inverse {d k p:ℕ}(hd:2≤d)(hk:2≤k)(hp:0<p)
    {H:Set ℂ}(F:Family d (k*p) H)(s:H)
    {μ:ℂ}(hμ:‖μ‖<1)(hMult:cycleMultiplier d (s:ℂ) (F.a s) (k*p)=μ^(d-1)) :
    let W:=orbitPoint d (s:ℂ) (F.a s) '' Iio (k*p)
    ∀ {ϖ:ℂ→ℂ},Univ Wᶜ ϖ→∀{A₀:ℝ},0<A₀→A₀/k≤1/32→
    InjOn ϖ (ball 0 (1-A₀/k))→
    ∀ {J C:Fin k→ℂ→ℂ} {I:ℂ→ℂ},
    (∀ j,DifferentiableOn ℂ (J j) (ball 0 (1-A₀/k)))→
    (∀ j,MapsTo (J j) (ball 0 (1-A₀/k)) (ball 0 1))→
    (∀ j,J j 0=0)→
    (∀ j,∀u∈ball (0:ℂ) (1-A₀/k),(criticalIter d (s:ℂ))^[j.val*p] (ϖ (J j u))=ϖ u)→
    (∀ j,DifferentiableOn ℂ (C j) (ball 0 (1-A₀/k)))→
    (∀ j,MapsTo (C j) (ball 0 (1-A₀/k)) (ball 0 1))→
    DifferentiableOn ℂ I (ball 0 (1-A₀/k))→MapsTo I (ball 0 (1-A₀/k)) (ball 0 1)→
    (∀ v∈ball (0:ℂ) (1-A₀/k),‖I v-v‖≤A₀/k)→
    (∀ j,∀ v∈ball (0:ℂ) (1-8*(A₀/k)),C j (J j v)=I v)→
    ∀{x:ℝ},200000000*A₀≤x→(448*Real.log (1/(1-‖μ‖)))^2≤x→
    ∀ v∈ball (0:ℂ) (1-x/k),∀ j>0,ϖ v≠orbitPoint d (s:ℂ) 0 j:=by
  intro W ϖ P A₀ hA₀ hε' hinj J C I hJd hJm hJ0 hJe hCd hCm hId hIm hInear hComp x hx hx2 v hv j hj
  have hWf:W.Finite:=(finite_Iio _).image _
  have hWo:IsOpen Wᶜ:=hWf.isClosed.isOpen_compl
  let i:ℕ:=(j-1)%(k*p)
  have hn:0<k*p:=Nat.mul_pos (by omega) hp
  have hi:i<k*p:=Nat.mod_lt _ hn
  let Φ:=phaseChart F s i
  have hΦd:DifferentiableOn ℂ Φ (ball 0 1):=phaseChart_holo F s i
  have hΦi:InjOn Φ (ball 0 1):=phaseChart_inj hd F s hi
  have hΦ0:Φ 0∈W:=⟨i,hi,phaseChart_center F s i |>.symm⟩
  have hΦW:∀ b∈ball (0:ℂ) 1,b≠0→Φ b∉W:=by
    rintro b hb hb0 ⟨l,hl,he⟩
    by_cases hlEq:i=l
    · subst l
      exact hb0 (hΦi hb (mem_ball_self one_pos) (he.symm.trans (phaseChart_center F s i).symm))
    · exact phaseChart_other_cycle_omitted hd F s hi hl hlEq b hb he.symm
  have hDyn:∀ b∈ball (0:ℂ) 1,∀ b'∈ball (0:ℂ) 1,∀ t,0 < t→t<k→
      (criticalIter d (s:ℂ))^[t*p] (Φ b)≠Φ b':=fun b hb b' hb' t ht htk=>
    actual_phase_nonreturn hd F s i (Nat.mul_pos ht hp) (Nat.mul_lt_mul_of_pos_right htk hp) b hb b' hb'
  have hEq:∀ {U:ℂ→ℂ},BasinLift d k p (s:ℂ) ϖ Φ U→
      ∀ t∈Lh,-1≤t.re→64*(A₀/k)≤1-‖U t‖→
        k*(‖deriv U t‖*(-t.re))^2≤200000*(1-‖U t‖):=by
    intro U BU t ht ht1 hDef
    exact eq_12_3 (div_pos hA₀ (by exact_mod_cast (show 0<k by omega))) hε'
      hJd hJm hJ0 hJe hCd hCm hId hIm hInear hComp hinj BU ht ht1 hDef
  obtain ⟨b,hb,hbr,hEqB⟩:=actual_mark_modulus hd F s hj
  have hbμ:=hbr.trans (actual_critical_radius_le_marked_coordinate hd F s hMult)
  rw [hEqB]
  exact not_in_disk (by omega) hWo P hA₀ hinj hΦd hΦi hΦ0 hΦW hDyn hEq hbμ hμ hx hx2 hv

end GeneralMultibrot.UnboundedActualTransport122
