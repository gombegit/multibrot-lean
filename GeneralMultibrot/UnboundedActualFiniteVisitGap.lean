/- Actual degree-d finite-visit estimate from finite/escaping orbit
area and Dirichlet. This is the physical input for [Jas26b, L4.1(a,b)]
in the uniform equipotential-radius delay. -/
module
public import GeneralMultibrot.UnboundedFiniteVisitGap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ENNReal
open GeneralMultibrot.UnboundedFiniteOrbitArea
open GeneralMultibrot.UnboundedFiniteVisitGap
namespace GeneralMultibrot.UnboundedActualFiniteVisitGap
set_option maxHeartbeats 3000000
variable [D:DynamicsDegree]

/-- Actual critical repetition by time N forces at most N positive
orbit images. The proof is explicit iteration arithmetic. -/
lemma encard_le_of_eq {c:ℂ} {s t:ℕ} (hst:s<t) (h:(f c)^[s] 0=(f c)^[t] 0):
    (range fun j:ℕ=>(f c)^[j+1] 0).encard≤(t:ℕ):=by
  classical
  have hsub:(range fun j:ℕ=>(f c)^[j+1] 0)⊆((Finset.Icc 1 t).image fun i=>(f c)^[i] 0:Finset ℂ):=by
    rintro _ ⟨j,rfl⟩
    induction j using Nat.strong_induction_on with
    | _ j ih=>
      rcases Nat.lt_or_ge j t with hj|hj
      · simp only [Finset.coe_image,mem_image,Finset.coe_Icc]
        exact ⟨j+1,⟨by omega,by omega⟩,rfl⟩
      · have e:(f c)^[j+1] 0=(f c)^[(j-(t-s))+1] 0:=by
          have e1:j+1=(j+1-t)+t:=by omega
          have e2:j-(t-s)+1=(j+1-t)+s:=by omega
          rw [e1,Function.iterate_add_apply,←h,←Function.iterate_add_apply,e2]
        simp only [e];exact ih _ (by omega)
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Finset.card_image_le.trans (by simp)

lemma encard_le_of_not_inj {c:ℂ} {t:ℕ} (h:¬InjOn (fun i:ℕ=>(f c)^[i] 0) (Iic t)):
    (range fun j:ℕ=>(f c)^[j+1] 0).encard≤(t:ℕ):=by
  simp only [InjOn,not_forall] at h
  obtain ⟨i,hi,j,hj,he,hij⟩:=h
  rw [mem_Iic] at hi hj
  rcases lt_or_gt_of_ne hij with h1|h1
  · exact (encard_le_of_eq h1 he).trans (by exact_mod_cast hj)
  · exact (encard_le_of_eq h1 he.symm).trans (by exact_mod_cast hi)

/-- A true finite critical orbit or a sufficiently high actual Green
potential forces a logarithmic multiplier distance at least a/j².
The fixed degree affects a, never the period l or the visit count j. -/
theorem actual_finite_visit_log_gap (hU:CuspUniformization) (hGB:GaussBonnet):
    ∃ a:ℝ,0<a∧∀ (c:ℂ) (l j:ℕ) (z m:ℂ),‖c‖≤3→2≤j→m≠0→IsCycle c l z m→
      (¬InjOn (fun i:ℕ=>(f c)^[i] 0) (Iic (j*l)) ∨
        (D.val:ℝ)^(-((j*l:ℕ):ℝ))≤greenPotential D.val c 0)→
      a/(j:ℝ)^2≤Real.log ‖m‖:=by
  classical
  obtain ⟨κ,hκ,hκ1,hEsc⟩:=est_escape hU hGB
  have hdR:(1:ℝ)<D.val:=by exact_mod_cast (show 1<D.val by have :=D.two_le;omega)
  have hd0:0<(D.val:ℝ):=by linarith
  obtain ⟨J,hJ⟩:=pow_unbounded_of_one_lt (Real.log escapeRadius+Real.log 4) hdR
  let C:=max (416000*π) (208000*π*(J+2:ℕ)/κ^2)
  have hC:0<C:=lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨a,ha,hGap⟩:=actual_log_gap_of_area hC
  refine ⟨a,ha,?_⟩
  intro c l j z m hc hj hm h hBad
  have hl:0<l:=h.pos
  have hlR:0<(l:ℝ):=by exact_mod_cast hl
  have hjR:(2:ℝ)≤j:=by exact_mod_cast hj
  have hj0:0<(j:ℝ):=by linarith
  rcases hBad with hFinite|hGreen
  · let O:=range (fun j:ℕ=>(f c)^[j+1] 0)
    have hOc:O.encard≤(j*l:ℕ):=encard_le_of_not_inj hFinite
    have hOf:O.Finite:=Set.finite_of_encard_le_coe hOc
    let S:Finset ℂ:=insert 0 (hOf.toFinset∪cyc c l z)
    have hOS:∀i,(f c)^[i] 0∈S:=by
      intro i
      cases i with
      | zero=>simp [S]
      | succ i=>exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hOf.mem_toFinset.2 ⟨i,rfl⟩))
    have hcS:c∈S:=by have hh:=hOS 1;simpa [f,criticalIter,zero_pow (by have:=D.two_le;omega:D.val≠0)] using hh
    have hZ:cyc c l z⊆S:=fun w hw=>Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)
    have hS:∀w∈S,f c w∈S:=by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl|hw
      · simpa using hOS 1
      · rcases Finset.mem_union.1 hw with hw|hw
        · obtain ⟨i,rfl⟩:=hOf.mem_toFinset.1 hw
          simpa only [Function.iterate_succ_apply' (f c) (i+1) 0] using hOS (i+1+1)
        · exact hZ (h.maps hw)
    have hzero:(0:ℂ)∉cyc c l z:=by
      intro hz
      have hh:cycleMultiplier D.val c 0 l=0:=(cycleMultiplier_eq_zero_iff D.two_le _ _ _).2 ⟨0,hl,rfl⟩
      rw [←deriv_iterate_eq_cycleMultiplier,(h.hasDerivAt hm hz).deriv] at hh
      exact hm hh
    have hz:z∈cyc c l z:=h.mem 0
    have hz0:0≠z:=fun he=>hzero (he.symm ▸ hz)
    have hS2:2≤S.card:=by
      have hpair:({0,z}:Finset ℂ)⊆S:=by
        intro w hw;simp only [Finset.mem_insert,Finset.mem_singleton] at hw
        rcases hw with rfl|rfl
        · simp [S]
        · exact hZ hz
      calc 2=({0,z}:Finset ℂ).card:=(Finset.card_pair hz0).symm
        _≤S.card:=Finset.card_le_card hpair
    have hOcard:hOf.toFinset.card≤j*l:=by
      have he:(hOf.toFinset:Set ℂ)=O:=hOf.coe_toFinset
      rw [←he,Set.encard_coe_eq_coe_finsetCard] at hOc
      exact_mod_cast hOc
    have hCard:S.card≤j*l+l+1:=by
      calc S.card≤(hOf.toFinset∪cyc c l z).card+1:=Finset.card_insert_le _ _
        _≤hOf.toFinset.card+(cyc c l z).card+1:=by gcongr;exact Finset.card_union_le _ _
        _≤j*l+l+1:=by rw [h.card];gcongr
    obtain ⟨b,hbS,hbz⟩:=Finset.exists_mem_ne (by omega:1<S.card) z
    obtain ⟨p,hp⟩:=hU ((S:Set ℂ)ᶜ) z S.finite_toSet.isClosed.isOpen_compl (isConnected_compl_finset S)
      (by simpa using hZ hz) (eventually_compl_finset S z) ⟨b,hbz,by simpa using hbS⟩
    have hcY:c∉(S:Set ℂ)ᶜ:=by simpa using hcS
    have hY:∀ w:ℂ,f c w∈(S:Set ℂ)ᶜ→w∈(S:Set ℂ)ᶜ:=fun w hw hws=>hw (hS w hws)
    have hNorm:1≤‖m‖:=one_le_norm hcY hY h hm hp
    apply hGap hj hNorm
    intro r hr δ hδ hδ2 hδm
    have he:=est_finite hU hGB hcS hS h hm hZ hS2 (by omega:1≤r) hδ hδ2 hδm
    have hCardR:(S.card:ℝ)≤(j:ℝ)*l+l+1:=by exact_mod_cast hCard
    have hl1:(1:ℝ)≤l:=by exact_mod_cast hl
    have hEst:(l:ℝ)/(104000*δ)≤4*π*(j:ℝ)*l:=by
      have hh:(S.card:ℝ)-1≤2*(j:ℝ)*l:=by nlinarith [mul_le_mul_of_nonneg_right hjR hlR.le]
      exact he.trans (by nlinarith [mul_le_mul_of_nonneg_left hh (show 0≤2*π by positivity)])
    rw [div_le_iff₀ (by positivity)] at hEst
    have hE:(l:ℝ)≤(416000*π*(j:ℝ)*δ)*l:=by nlinarith only [hEst]
    have hE2:1≤416000*π*(j:ℝ)*δ:=le_of_mul_le_mul_right (show (1:ℝ)*l≤(416000*π*(j:ℝ)*δ)*l by simpa only [one_mul] using hE) hlR
    exact hE2.trans (by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hj0.le) hδ.le)
  · let Nmax:=j*l+J
    have hNmax:escapeRadius≤‖(f c)^[Nmax] 0‖:=by
      by_contra! hsmall
      have hGu:greenPotential D.val c ((f c)^[Nmax] 0)≤Real.log escapeRadius+Real.log 4:=by
        have hh:=greenPotential_error D.val D.two_le c ((f c)^[Nmax] 0)
        have hlog:logPlus ((f c)^[Nmax] 0)≤Real.log escapeRadius:=by
          unfold logPlus
          have hR:(10000:ℝ)≤escapeRadius:=by unfold escapeRadius;linarith [show 0≤(100:ℝ)^D.val by positivity]
          exact Real.log_le_log (by positivity) (max_le (by linarith) hsmall.le)
        have hlogc:Real.log (1+‖c‖)≤Real.log 4:=Real.log_le_log (by positivity) (by linarith)
        linarith [neg_le_abs (logPlus ((f c)^[Nmax] 0)-greenPotential D.val c ((f c)^[Nmax] 0))]
      rw [greenPotential_iterate D.val D.two_le] at hGu
      have hGlo:(D.val:ℝ)^J≤(D.val:ℝ)^Nmax*greenPotential D.val c 0:=by
        have hh:=mul_le_mul_of_nonneg_left hGreen (show 0≤(D.val:ℝ)^Nmax by positivity)
        rw [Real.rpow_neg hd0.le,Real.rpow_natCast] at hh
        dsimp [Nmax] at hh ⊢
        rw [pow_add] at hh ⊢
        have hhE:(D.val:ℝ)^(j*l)*(D.val:ℝ)^J*((D.val:ℝ)^(j*l))⁻¹=(D.val:ℝ)^J:=by field_simp
        rwa [hhE] at hh
      exact (not_lt_of_ge (hGlo.trans (by simpa [mul_comm] using hGu))) hJ
    have hExist:∃N:ℕ,escapeRadius≤‖(f c)^[N] 0‖:=⟨Nmax,hNmax⟩
    let N:=Nat.find hExist
    have hN:escapeRadius≤‖(f c)^[N] 0‖:=Nat.find_spec hExist
    have hNi:∀i<N,‖(f c)^[i] 0‖<escapeRadius:=fun i hi=>not_le.1 (Nat.find_min hExist hi)
    have hNle:N≤Nmax:=Nat.find_min' hExist hNmax
    obtain ⟨hNorm,hArea⟩:=hEsc c N hc hN hNi l z m h hm
    apply hGap hj hNorm
    intro r hr δ hδ hδ2 hδm
    have he:=hArea r (by omega) δ hδ hδ2 hδm
    have hNleR:(N:ℝ)≤(j:ℝ)*l+J:=by exact_mod_cast hNle
    have hJmul:(N:ℝ)+l≤((J+2:ℕ):ℝ)*(j:ℝ)*l:=by
      have hl1:(1:ℝ)≤l:=by exact_mod_cast hl
      have hjl:1≤(j:ℝ)*l:=by nlinarith
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hjl (show 0≤(J:ℝ) by positivity),mul_le_mul_of_nonneg_right hjR hlR.le]
    have hEst:κ^2*((l:ℝ)/(104000*δ))≤2*π*(((J+2:ℕ):ℝ)*(j:ℝ)*l):=he.trans (mul_le_mul_of_nonneg_left hJmul (by positivity))
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)] at hEst
    have hE:κ^2*(l:ℝ)≤((208000*π*((J+2:ℕ):ℝ)/κ^2)*(j:ℝ)*δ)*κ^2*l:=by
      have hEq:(208000*π*((J+2:ℕ):ℝ)/κ^2)*(j:ℝ)*δ*κ^2*l=2*π*(((J+2:ℕ):ℝ)*(j:ℝ)*l)*(104000*δ):=by field_simp;ring
      rwa [hEq]
    have hE2:1≤(208000*π*((J+2:ℕ):ℝ)/κ^2)*(j:ℝ)*δ:=by
      have hh:=le_of_mul_le_mul_right hE hlR
      exact le_of_mul_le_mul_right (show 1*κ^2≤_ by simpa only [one_mul] using hh) (show 0<κ^2 by positivity)
    exact hE2.trans (by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hj0.le) hδ.le)

end GeneralMultibrot.UnboundedActualFiniteVisitGap
