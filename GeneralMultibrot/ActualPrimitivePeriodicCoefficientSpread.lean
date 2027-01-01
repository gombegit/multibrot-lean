/- First-entry spread of a bounded measurable coefficient from the
critical compactum of a true primitive cycle. The coefficient need
only be invariant almost everywhere for the actual p-return; no
global invariance of an arbitrary interpolated field is assumed. -/
module
public import GeneralMultibrot.RigidityCoefficientSpread
public import GeneralMultibrot.ActualBoundaryInvariantCoefficient
public import GeneralMultibrot.ActualAKLSCentralOverwriteBundle
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory
open scoped ComplexConjugate
open GeneralMultibrot GeneralMultibrot.RigidityCoefficientSpread
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.ActualBoundaryInvariantCoefficient
namespace GeneralMultibrot.ActualPrimitivePeriodicCoefficientSpread
set_option maxHeartbeats 2800000

lemma actual_ae_all_dl_ne_zero {d:ℕ}(hd:0<d)(c:ℂ):
    ∀ᵐ z:ℂ,∀n:ℕ,dl d c n z≠0:=by
  rw [ae_all_iff]
  intro n
  induction n with
  | zero=>exact Filter.Eventually.of_forall fun z=>by simp [dl]
  | succ n ih=>
    have h0:∀ᵐ z:ℂ,z≠0:=measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
    filter_upwards [ae_criticalIter d hd c ih,h0] with z hz hz0
    exact mul_ne_zero hz (mul_ne_zero (by exact_mod_cast hd.ne') (pow_ne_zero _ hz0))

/-- A coefficient on phase zero with exact first return p and
genuine p-return invariance extends by the actual first-hit
pullback to an invariant coefficient on the entire plane. The
nonentry set carries zero; no uniform entry time is presumed. -/
theorem actual_periodic_coefficient_spread {d p:ℕ}(hd:2≤d)(hp:0<p)
    {a:ℂ}{K:Set ℂ}(hK:MeasurableSet K)(hSub:K⊆filledJuliaSet d a)
    (hReturn:MapsTo ((criticalIter d a)^[p]) K K)
    (hFirst:∀z∈K,∀j:ℕ,0<j → j<p → (criticalIter d a)^[j] z∉K)
    {ν:ℂ → ℂ}(hν:Measurable ν){κ:ℝ}(hκ:∀z,‖ν z‖≤κ)
    (h0:∀z∉K,ν z=0)
    (hInv:∀ᵐ z:ℂ,z∈K → 
      ν ((criticalIter d a)^[p] z)*conj (dl d a p z)=ν z*dl d a p z):
    ∃μ:ℂ → ℂ,Measurable μ∧(∀z,‖μ z‖≤κ)∧
      (∀z∈K,μ z=ν z)∧(∀z∉filledJuliaSet d a,μ z=0)∧
      ∀ᵐ z:ℂ,μ (criticalIter d a z)*conj (dd d z)=μ z*dd d z:=by
  classical
  let f:=criticalIter d a
  have hfc:Continuous f:=by unfold f criticalIter;fun_prop
  have hF(k:ℕ):Measurable f^[k]:=(hfc.iterate k).measurable
  let q:ℕ → ℂ → Prop:=fun k z=>f^[k] z∈K∨∀m,f^[m] z∉K
  have hex:∀z,∃k,q k z:=by
    intro z
    by_cases he:∃k,f^[k] z∈K
    · exact he.imp fun _ h=>Or.inl h
    · push_neg at he;exact ⟨0,Or.inr he⟩
  let m:ℕ → ℂ → ℂ:=fun k z=>ν (f^[k] z)*conj (dl d a k z)/dl d a k z
  let μ:ℂ → ℂ:=fun z=>m (Nat.find (hex z)) z
  have first:∀z k,f^[k] z∈K → (∀i<k,f^[i] z∉K) → μ z=m k z:=by
    intro z k hk hmin
    change m (Nat.find (hex z)) z=m k z
    congr 1
    refine (Nat.find_eq_iff _).2 ⟨Or.inl hk,fun i hi h=>?_⟩
    rcases h with h|h
    · exact hmin i hi h
    · exact h k hk
  have never:∀z,(∀i,f^[i] z∉K) → μ z=0:=by
    intro z hz
    dsimp [μ,m];rw [h0 _ (hz _),zero_mul,zero_div]
  have onK:∀z∈K,μ z=ν z:=by
    intro z hz
    rw [first z 0 hz (fun i hi=>False.elim (Nat.not_lt_zero _ hi))]
    simp [m,dl]
  have hMeas:Measurable μ:=Measurable.find (fun k=>
    ((hν.comp (hF k)).mul (continuous_conj.measurable.comp (dl_cont d a k).measurable)).div
      (dl_cont d a k).measurable) (fun k=>by
    have he:{z|q k z}=f^[k] ⁻¹'K∪⋂m,(f^[m] ⁻¹'K)ᶜ:=by ext z;simp [q]
    rw [he];exact ((hF k) hK).union (MeasurableSet.iInter fun j=>((hF j) hK).compl)) hex
  have hFilled:∀k z,f^[k] z∈filledJuliaSet d a↔z∈filledJuliaSet d a:=by
    intro k
    induction k with
    | zero=>simp
    | succ k ih=>
      intro z;rw [iterate_succ_apply',show f (f^[k] z)∈filledJuliaSet d a↔f^[k] z∈filledJuliaSet d a by
        change f^[k] z∈(criticalIter d a)⁻¹'filledJuliaSet d a↔_
        rw [preimage_filledJuliaSet hd a],ih]
  refine ⟨μ,hMeas,fun z=>turn_le _ (hκ _),onK,
    fun z hz=>never z (fun i hi=>hz ((hFilled i z).1 (hSub hi))),?_⟩
  filter_upwards [hInv,actual_ae_all_dl_ne_zero (by omega:0<d) a,
    ae_criticalIter d (by omega:0<d) a (actual_ae_all_dl_ne_zero (by omega:0<d) a)] with z hI hn hn'
  have hD:dd d z≠0:=by
    have he:=hn 1
    simpa only [dl,one_mul] using he
  by_cases hz:z∈K
  · have hFhit:f^[p-1] (f z)∈K:=by
      rw [←iterate_succ_apply,show (p-1).succ=p by omega]
      exact hReturn hz
    have hFirst':∀i<p-1,f^[i] (f z)∉K:=by
      intro i hi
      rw [←iterate_succ_apply]
      exact hFirst z hz (i+1) (by omega) (by omega)
    rw [onK z hz,first (f z) (p-1) hFhit hFirst']
    let k:=p-1
    have hk:k+1=p:=by dsimp [k];omega
    have hI':ν (f^[k] (f z))*conj (dl d a k (f z)*dd d z)=
        ν z*(dl d a k (f z)*dd d z):=by
      have h:=hI hz
      rw [←hk,iterate_succ_apply,dl] at h
      exact h
    change ν (f^[k] (f z))*conj (dl d a k (f z))/dl d a k (f z)*conj (dd d z)=ν z*dd d z
    have hN:dl d a k (f z)≠0:=hn' k
    rw [map_mul] at hI'
    calc _=(ν (f^[k] (f z))*conj (dl d a k (f z))*conj (dd d z))/dl d a k (f z):=by ring
         _=ν z*dd d z:=(div_eq_iff hN).2 (by linear_combination hI')
  · by_cases h:∃k,f^[k] (f z)∈K
    · let k:=Nat.find h
      have hh:=Nat.find_spec h
      have hmin:=fun i (hi:i<k)=>Nat.find_min h hi
      rw [first (f z) k hh hmin,first z (k+1) hh (fun i hi=>by
        rcases i with _|i
        · exact hz
        · exact hmin i (by omega))]
      let e:=dl d a k (f z)
      have he:e≠0:=hn' k
      change ν (f^[k] (f z))*conj e/e*conj (dd d z)=ν (f^[k] (f z))*conj (e*dd d z)/(e*dd d z)*dd d z
      rw [map_mul]
      field_simp [hD,he]
      <;> ring
    · push_neg at h
      rw [never _ h,never z (fun i=>by rcases i with _|i;exact hz;exact h i)]
      simp

/-- Boundary openness of the actual normalized holomorphic
deformation family kills any invariant Beltrami coefficient on
an empty-interior filled set. No assertion of measure zero of this
set is made. -/
theorem actual_boundary_empty_interior_no_invariant_coefficient {d:ℕ}(hd:2≤d)
    {a:ℂ}(ha:a∈frontier (multibrotSet d))(hEmpty:interior (filledJuliaSet d a)=∅)
    (β:NoWanderingDomains.BeltramiCoeff)
    (hOff:∀z∉filledJuliaSet d a,β.μ z=0)
    (hInv:∀ᵐ z:ℂ,β.μ (criticalIter d a z)*conj (dd d z)=β.μ z*dd d z):
    ∀ᵐ z:ℂ,β.μ z=0:=by
  obtain ⟨E,hE,hEq,_,_,_⟩:=actual_boundary_invariant_coefficient_exterior_identity hd ha β hOff hInv
  have hDense:closure ((filledJuliaSet d a)ᶜ)=univ:=by rw [closure_compl,hEmpty,compl_empty]
  have he:(⇑E:ℂ → ℂ)=id:=by funext z;exact hEq z (by rw [hDense];exact mem_univ z)
  have hDer:∀z:ℂ,dz (⇑E) z=1:=by
    intro z;rw [he,dz_eq_deriv_of_differentiableAt_complex differentiableAt_id,deriv_id]
  have hBar:∀z:ℂ,dzbar (⇑E) z=0:=by intro z;rw [he];exact dzbar_eq_zero_of_differentiableAt_complex differentiableAt_id
  filter_upwards [hE.2.2] with z hz
  change dzbar (⇑E) z=β.μ z*dz (⇑E) z at hz
  rwa [hDer,hBar,mul_one,eq_comm] at hz

end GeneralMultibrot.ActualPrimitivePeriodicCoefficientSpread
