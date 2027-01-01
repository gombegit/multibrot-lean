/- Actual finite parent phases are the vertices of the genuine marked child cycle. -/
module
public import GeneralMultibrot.UnboundedRealCollars
public import GeneralMultibrot.UnboundedActualCycLabels
public import GeneralMultibrot.ActualSatelliteLocalRootCount
public import GeneralMultibrot.ActualShortestPortraitSector
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualVertexFromParent
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot UnboundedNearRoot.Cyc
open UnboundedActualCycLabels UnboundedMarkedMultiplierCover
open ActualSatelliteLocalRootCount UnboundedParameterChart ActualShortestPortraitSector
variable [Deg : CuspDegree]
set_option maxHeartbeats 2100000

lemma idx_eq_of_dvd {p : ℕ} {i j : ℤ} (h : (p:ℤ)∣j-i) : idx p j=idx p i := by
  have he := (Int.modEq_iff_dvd.2 h : i≡j [ZMOD p])
  exact congrArg Int.toNat he.symm

lemma idx_factor {p k : ℕ} (hp : 0<p) (hk : 0<k) (i : ℤ) : idx (p*k) i%p=idx p i := by
  have hh : (p:ℤ)∣(p*k:ℕ) := by exact_mod_cast (dvd_mul_right p k)
  have hn : 0<p*k := Nat.mul_pos hp hk
  apply Int.ofNat_inj.1
  rw [Int.natCast_mod,idx_cast hn,idx_cast hp,Int.emod_emod_of_dvd _ hh]

lemma same_parent_iff {K Λ : ℝ} (W : Cyc K Λ) {p k l : ℕ} {ν : ℤ}
    (hn : W.n=p*k) (hh : W.h=p*l) (hinv : (k:ℤ)∣ν*(l:ℤ)-1) (i j : ℤ) :
    W.Same i j ↔ (p:ℤ)∣j-i := by
  constructor
  · rintro ⟨m,hm⟩
    rw [hn,hh,Nat.cast_mul,Nat.cast_mul] at hm
    have h1 : (p:ℤ)∣j-(i+m*((p:ℤ)*l)) := (dvd_mul_right (p:ℤ) (k:ℤ)).trans hm
    have h2 : (p:ℤ)∣m*((p:ℤ)*l) := ⟨m*l,by ring⟩
    convert dvd_add h1 h2 using 1
    ring
  · rintro ⟨m,hm⟩
    obtain ⟨u,hu⟩ := hinv
    refine ⟨ν*m,?_⟩
    rw [hn,hh,Nat.cast_mul,Nat.cast_mul]
    refine ⟨-m*u,?_⟩
    linear_combination hm-((p:ℤ)*m)*hu

/-- Exact vertex data follows from a genuine old period-p branch on
this same log parameter, with every local fixed point accounted for. -/
theorem actual_vertices_of_marked_parent {K ε : ℝ} (hε : 0<ε) {p k l : ℕ} (hk : 2≤k)
    {ν a : ℤ} (hInv : (k:ℤ)∣ν*(l:ℤ)-1) {c₀ z₀ : ℂ}
    (hz : ExactPeriodicPoint Deg.d c₀ z₀ p)
    (hξ : IsPrimitiveRoot (cycleMultiplier Deg.d c₀ z₀ p) k)
    {C Z B : ℂ→ℂ} (W : Cyc K (Real.log ε))
    (hn : W.n=p*k) (hkW : W.k=k) (hh : W.h=p*l) (hc : W.c=C)
    (hw : ∀ i,W.w i=mark Deg.d (p*k) C Z (i+a))
    (hZ : ∀ s∈logHalfPlane ε,ExactPeriodicPoint Deg.d (C s) (Z s) (p*k))
    (hB : ∀ s∈logHalfPlane ε,ExactPeriodicPoint Deg.d (C s) (B s) p)
    (hCc : AnalyticOnNhd ℂ C (logHalfPlane ε)) (hBc : AnalyticOnNhd ℂ B (logHalfPlane ε))
    (hCto : Tendsto C (comap re atBot) (𝓝 c₀))
    (hZto : Tendsto Z (comap re atBot) (𝓝 z₀)) (hBto : Tendsto B (comap re atBot) (𝓝 z₀)) :
    ∃ V : Vert W, (∀ i,V.α i=mark Deg.d p C B (i+a)) ∧
      ∀ i,V.α₀ i=orbitPoint Deg.d c₀ z₀ (idx p (i+a)) := by
  classical
  have hp := hz.1
  have hk0 : 0<k := by omega
  have hpN : p<p*k := by simpa using Nat.mul_lt_mul_of_pos_left (show 1<k by omega) hp
  let α := fun i=>mark Deg.d p C B (i+a)
  let α₀ := fun i=>orbitPoint Deg.d c₀ z₀ (idx p (i+a))
  have hSame := same_parent_iff W hn hh hInv
  have hαexact : ∀ i s,s∈logHalfPlane ε→ExactPeriodicPoint Deg.d (C s) (α i s) p := fun i s hs=>mark_exact (hB s hs) _
  have hαlim : ∀ i,Tendsto (α i) (comap re atBot) (𝓝 (α₀ i)) := by
    intro i
    exact (continuous_orbitPoint_joint Deg.d (idx p (i+a))).continuousAt.tendsto.comp (hCto.prodMk_nhds hBto)
  have hWlim : ∀ i,Tendsto (W.w i) (comap re atBot) (𝓝 (α₀ i)) := by
    intro i
    rw [hw i]
    have hT := (continuous_orbitPoint_joint Deg.d (idx (p*k) (i+a))).continuousAt.tendsto.comp (hCto.prodMk_nhds hZto)
    have he : orbitPoint Deg.d c₀ z₀ (idx (p*k) (i+a))=α₀ i := by
      unfold α₀
      rw [←idx_factor hp hk0 (i+a)]
      exact ((show IsPeriodicPt (criticalIter Deg.d c₀) p z₀ from hz.periodic.2).iterate_mod_apply _).symm
    rw [←he]
    exact hT
  have hSameEq : ∀ i j,W.Same i j→α j=α i := by
    intro i j hij
    have hdv := (hSame i j).1 hij
    have hdv' : (p:ℤ)∣j+a-(i+a) := by simpa using hdv
    unfold α mark
    rw [idx_eq_of_dvd hdv']
  have hne : ∀ i j s,s∈logHalfPlane ε→α i s≠W.w j s := by
    intro i j s hs he
    have ho := hαexact i s hs
    rw [he,hw j] at ho
    exact hpN.ne ((mark_exact (hZ s hs) (j+a)).2.symm.trans ho.2).symm
  have hFix : ∀ i,∃ η>0,∀ᶠ s in comap re atBot,∀ z∈ball (α₀ i) η,
      (f (W.c s))^[W.n] z=z→z=α i s∨∃ j,z=W.w j s := by
    intro i
    have hzI : ExactPeriodicPoint Deg.d c₀ (α₀ i) p := exact_periodic_shift hz _
    have hξI : IsPrimitiveRoot (cycleMultiplier Deg.d c₀ (α₀ i) p) k := by
      unfold α₀
      rw [cycleMultiplier_periodic_shift hz.periodic]
      exact hξ
    obtain ⟨γ,hγ0,hγ,hγfix,U,hU,hCount⟩ := actual_satellite_local_nonparent_count Deg.hd hk hzI hξI
    obtain ⟨U₁,hU₁,U₂,hU₂,hUU⟩ := mem_nhds_prod_iff.1 hU
    obtain ⟨η,hη,hηU⟩ := Metric.mem_nhds_iff.1 hU₂
    have hξ1 : cycleMultiplier Deg.d c₀ (α₀ i) p≠1 := by
      intro he
      exact (by omega : ¬ k≤1) (Nat.le_of_dvd one_pos (hξI.dvd_of_pow_eq_one 1 (by rw [he,one_pow])))
    have hγT : Tendsto (fun s=>γ (C s)) (comap re atBot) (𝓝 (α₀ i)) :=
      hγ0 ▸ hγ.continuousAt.tendsto.comp hCto
    have hαG : ∀ᶠ s in comap re atBot,α i s=γ (C s) := by
      have hnear := (hCto.prodMk_nhds ((hαlim i).prodMk_nhds hγT)).eventually (simplePeriodic_unique_near hξ1)
      filter_upwards [hnear,hCto.eventually hγfix,tendsto_comap.eventually_lt_atBot (Real.log ε)] with s hh hf hs
      exact hh (hαexact i s hs).periodic.2 hf
    have hL : ∀ j : Fin k,Tendsto (fun s=>W.w (i+p*(j:ℕ)) s) (comap re atBot) (𝓝 (α₀ i)) := by
      intro j
      have hj : (p:ℤ)∣i+p*(j:ℕ)-i := ⟨j,by ring⟩
      have ha : α₀ (i+p*(j:ℕ))=α₀ i := by
        unfold α₀
        rw [idx_eq_of_dvd (show (p:ℤ)∣i+p*(j:ℕ)+a-(i+a) from by simpa using hj)]
      rw [←ha]
      exact hWlim _
    have hKids : ∀ᶠ s in comap re atBot,∀ j:Fin k,(C s,W.w (i+p*(j:ℕ)) s)∈U :=
      Filter.eventually_all.2 (fun j=>(hCto.prodMk_nhds (hL j)).eventually hU)
    refine ⟨η,hη,?_⟩
    filter_upwards [hCto.eventually hU₁,hαG,hKids,tendsto_comap.eventually_lt_atBot (Real.log ε)] with s hsU hG hK hs
    intro z hzB hzF
    by_contra! hbad
    let X : Fin (k+1)→ℂ := fun j=>if j.val<k then W.w (i+p*j.val) s else z
    have hX : ∀ j,(C s,X j)∈U ∧ X j≠γ (C s) ∧ orbitPoint Deg.d (C s) (X j) (p*k)=X j := by
      intro j
      by_cases hj:j.val<k
      · have hW := mark_exact (hZ s hs) (i+p*j.val+a)
        have hXeq : X j=W.w (i+p*j.val) s := if_pos hj
        rw [hXeq]
        refine ⟨hK ⟨j.val,hj⟩,?_,?_⟩
        · rw [←hG];exact (hne i _ s hs).symm
        · rw [hw];exact hW.periodic.2
      · rw [show X j=z from if_neg hj]
        exact ⟨hUU ⟨hsU,hηU hzB⟩,hG ▸ hbad.1,by rwa [←hc,←hn]⟩
    have hXi : Injective X := by
      intro j q he
      by_cases hj : j.val<k
      · by_cases hq : q.val<k
        · have hh : W.w (i+p*j.val) s=W.w (i+p*q.val) s := by simpa [X,hj,hq] using he
          have hdv : (W.n:ℤ)∣i+p*j.val-(i+p*q.val) := by by_contra hcontra;exact W.ne _ _ _ hs hcontra hh
          rw [hn,Nat.cast_mul] at hdv
          have hdv' : (k:ℤ)∣(j.val:ℤ)-q.val := by
            apply Int.dvd_of_mul_dvd_mul_right (show (p:ℤ)≠0 by exact_mod_cast hp.ne')
            convert hdv using 1 <;> ring
          have hjq : j.val=q.val := by
            obtain ⟨m,hm⟩ := hdv'
            have hmk : -(k:ℤ)<(j.val:ℤ)-q.val ∧ (j.val:ℤ)-q.val<(k:ℤ) := by omega
            have hm0 : m=0 := by
              by_contra hm'
              rcases lt_or_gt_of_ne hm' with hmneg|hmpos
              · have hh := mul_le_mul_of_nonneg_left (show m≤-1 by omega) (show (0:ℤ)≤k by positivity);nlinarith
              · have hh := mul_le_mul_of_nonneg_left (show 1≤m by omega) (show (0:ℤ)≤k by positivity);nlinarith
            rw [hm0,mul_zero] at hm
            omega
          exact Fin.ext hjq
        · exact (hbad.2 _ (by simpa [X,hj,hq] using he.symm)).elim
      · by_cases hq:q.val<k
        · exact (hbad.2 _ (by simpa [X,hj,hq] using he)).elim
        · exact Fin.ext (by omega)
    exact hCount (C s) X hX hXi
  let V : Vert W :=
    { α:=α,α₀:=α₀,same:=hSameEq
      cont:=fun i s hs=>(mark_analytic hCc hBc (i+a) s hs).continuousAt
      dyn:=fun i s hs=>by
        have he := mark_add_nat (hB s hs) (i+a) 1
        have hi : i+1+a=i+a+1 := by ring
        simpa [α,hc,hi,orbitPoint,Function.iterate_one] using he.symm
      ne_w:=hne
      lim_w:=hWlim,lim_α:=hαlim
      ne₀:=fun i j hij=>by
        intro he
        have hdv : ¬(p:ℤ)∣j+a-(i+a) := by
          rw [add_sub_add_right_eq_sub]
          exact fun h=>hij ((hSame i j).2 h)
        exact mark_ne (C:=fun _=>c₀) (Z:=fun _=>z₀) (s:=0) hz hdv he.symm
      fix:=hFix }
  exact ⟨V,fun _=>rfl,fun _=>rfl⟩

end GeneralMultibrot.UnboundedActualVertexFromParent
