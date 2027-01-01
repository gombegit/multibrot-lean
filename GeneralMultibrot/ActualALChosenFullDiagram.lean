/- Reconstructed source from the SHA-verified pre-rollback canonical area proof.
Pending kernel verification. Keeps the caller's literal marked system. -/
module
public import GeneralMultibrot.CanonicalActualFullMarkedPhysicalDiagram
public import GeneralMultibrot.ActualALPhysicalMarkedEndSystem

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory Bornology
open scoped Real ENNReal Classical
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.CanonicalActualFullMarkedPhysicalDiagram
noncomputable section
namespace GeneralMultibrot.ActualALChosenFullDiagram
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι] {Y : Set ℂ} {N : ι → Filter ℂ}
  {P : ι → ℂ → ℂ} {h : ι → ℝ}

theorem finite_measured_diagram_with_actual_ideal_deficit_card (H : Sys Y N P h) (hY : IsOpen Y)
    {p : ℕ} (hp : 2 ≤ p) (hB : ∫⁻ z in core Y P h,
      ENNReal.ofReal (GeneralMultibrot.CanonicalHyperbolic.lam Y z ^ 2) ≤
      ENNReal.ofReal (2 * π * (p - 1))) :
    ∃ (m : ℕ) (A : Fin m → Arc P h) (D : MeasuredCanonicalFamily H A)
      (K : Finset (Fin m)),
      m ≤ 14*p ∧ K.card ≤ 3*p ∧
      (∀ a b, a ≠ b → ¬ (A a).Rel H.pos (A b)) ∧
      (∀ b : Arc P h, 2 < b.wid → ∃ i, b.Rel H.pos (A i)) ∧
      (∀ e, ∑ k ∈ K, incid A k e * D.X k ≤ 1/h e) ∧
      (∑ e, (1/h e - ∑ k ∈ K, incid A k e * D.X k) ≤ 53 * p) ∧
      ∀e,1/h e-∑k∈K,incid A k e*(A k).ell≤53*p := by
  classical
  obtain ⟨m,A,E,hA,hcomplete,hE,hcover,hcost⟩ := select H hY hp hB
  obtain ⟨D⟩ := exists_measured_canonical_family H A hA
  let K : Finset (Fin m) := Finset.univ.filter fun k => k.val < 3*p
  have hcard : K.card ≤ 3*p := by
    let f : K → Fin (3*p) := fun k => ⟨k.val.val, (Finset.mem_filter.mp k.property).2⟩
    have hi : Injective f := by
      intro x y e
      have e' : x.val.val = y.val.val := congrArg (fun k : Fin (3*p) => k.val) e
      exact Subtype.ext (Fin.ext e')
    have := Fintype.card_le_of_injective f hi
    simpa using this
  have hfull (b : Arc P h) (hb : 2 < b.wid) : ∃ i, b.Rel H.pos (A i) := by
    obtain ⟨R⟩ := exists_rec H GeneralMultibrot.CanonicalQuadIntegral.quadMap b
    have hg : b.Good := R.good (H.pos _) (by rw [← R.wid]; exact hb.le)
    exact hcomplete b hg
  have hE0:0≤∑e,E e:=Finset.sum_nonneg (fun e _=>hE e)
  have htail0:0≤∑k ∈ Finset.univ.filter (fun k:Fin m=>3*p≤k.val),(A k).ell:=
    Finset.sum_nonneg (fun k _=>(Arc.ell_pos H (A k)).le)
  have hmR:(m:ℝ)≤14*(p:ℝ):=by linarith
  have hm:m≤14*p:=by exact_mod_cast hmR
  refine ⟨m,A,D,K,hm,hcard,hA,hfull,D.incidence hA K,?_,?_⟩
  rotate_left
  · intro e
    have hbound (e : ι) : 1/h e ≤ E e + ∑ k, incid A k e * (A k).ell := by
      rw [← sum_oriented_ell (H:=H)]
      exact hcover e
    let Ktail:=Finset.univ.filter (fun k:Fin m=>3*p≤k.val)
    have hsplit:(∑k∈K,incid A k e*(A k).ell)+(∑k∈Ktail,incid A k e*(A k).ell)=∑k,incid A k e*(A k).ell:=by
      dsimp [K,Ktail]
      simpa only [not_lt] using Finset.sum_filter_add_sum_filter_not (Finset.univ:Finset (Fin m))
        (fun k=>k.val<3*p) (f:=fun k=>incid A k e*(A k).ell)
    have hEone:E e≤∑e,E e:=Finset.single_le_sum (f:=E) (fun i _=>hE i) (Finset.mem_univ e)
    have htailOne:(∑k∈Ktail,incid A k e*(A k).ell)≤2*∑k∈Ktail,(A k).ell:=by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_right _ (Arc.ell_pos H (A k)).le
      unfold incid
      split_ifs <;> norm_num
    have h1:=hbound e
    rw [←hsplit] at h1
    change ∑e,E e + 4*(m:ℝ)+2*∑k∈Ktail,(A k).ell≤53*p at hcost
    linarith [show (0:ℝ)≤m from Nat.cast_nonneg m]
  -- actual measured-rectangle deficit, from the same retained list.
  have hbound (e : ι) : 1/h e ≤ E e + ∑ k, incid A k e * (A k).ell := by
    rw [← sum_oriented_ell (H:=H)]
    exact hcover e
  let cost : Fin m → ℝ := fun k => (A k).ell - if k ∈ K then D.X k else 0
  have hdef (e : ι) : 1/h e - ∑ k ∈ K, incid A k e * D.X k ≤
      E e + ∑ k, incid A k e * cost k := by
    have hq : ∑ k ∈ K, incid A k e * D.X k =
        ∑ k, incid A k e * (if k ∈ K then D.X k else 0) := by
      simp only [mul_ite, mul_zero]
      rw [← Finset.sum_filter]; simp
    rw [hq]
    simp only [cost, mul_sub, Finset.sum_sub_distrib]
    linarith [hbound e]
  have htail : ∑ k, 2 * cost k ≤ 4*m + 2 * ∑ k ∈ Finset.univ.filter
      (fun k : Fin m => 3*p ≤ k.val), (A k).ell := by
    have hs (k : Fin m) : 2*cost k ≤ 4 + if 3*p ≤ k.val then 2*(A k).ell else 0 := by
      have hell := (D.R k).ell_le (H.pos _)
      by_cases hk : k ∈ K
      · have hk' : k.val < 3*p := (Finset.mem_filter.mp hk).2
        have hx : (D.R k).W - 2 ≤ D.X k := by rw [D.width_eq]; exact le_max_right _ _
        simp only [cost, if_pos hk, if_neg (not_le.mpr hk')]
        linarith
      · have hk' : 3*p ≤ k.val := by
          simpa [K, not_lt] using hk
        simp only [cost, if_neg hk, if_pos hk']
        linarith
    have HH := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hs k
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.sum_filter] at HH
    simp only [nsmul_eq_mul] at HH
    rw [Finset.mul_sum]
    linarith
  have ht := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hdef e
  rw [Finset.sum_add_distrib, Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun e k => incid A k e * cost k)] at ht
  have hsum : ∑ k, ∑ e, incid A k e * cost k = ∑ k, 2*cost k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, incid_sum]
  rw [hsum] at ht
  exact ht.trans (by linarith [htail,hcost])


/-- All true measured geometry on one already chosen marked physical system.
The complete list cardinal bound is derived from the same area-selection cost. -/
theorem actual_AL_full_diagram_on_marked_system {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
    (L:PhysicalHoles U K)(B:MarkedSystem U K):
    ∃ (m:ℕ)(a:Fin m→Arc B.P B.h)(D:MeasuredCanonicalFamily B.S a)(J:Finset (Fin m)),
      m≤14*p∧J.card≤3*p∧
      (∀i j,i≠j→¬(a i).Rel B.S.pos (a j))∧
      (∀b:Arc B.P B.h,2<b.wid→∃i,b.Rel B.S.pos (a i))∧
      (∀e,∑k∈J,incid a k e*D.X k≤1/B.h e)∧
      (∑e,(1/B.h e-∑k∈J,incid a k e*D.X k)≤53*p)∧
      (∀e,1/B.h e-∑k∈J,incid a k e*(a k).ell≤53*p)∧
      ∃M:∀i,FullMarkedFlower B.S (a i),
        (∀i,D.R i=(M i).M.R)∧
        (∀i x,x∈Ioo 0 (D.X i)→∀O∈physicalF U K (a i).e,(D.q i)⁻¹'O∈𝓝[Bx (D.X i)] (x:ℂ))∧
        (∀i x,x∈Ioo 0 (D.X i)→∀O∈physicalF U K (a i).f,(D.q i)⁻¹'O∈𝓝[Bx (D.X i)] ((x:ℂ)+I)):=by
  obtain ⟨m,a,D₀,J,hm,hJ,hneq,hFull,hInc,hErr,hIdeal⟩:=
    finite_measured_diagram_with_actual_ideal_deficit_card B.S L.openDomain L.two
      (L.core_area B.S B.conn B.exhaust B.outerTurn B.innerTurn)
  obtain ⟨D,M,hX,hR,hLo,hHi⟩:=actual_full_measured_family_preserves_width D₀ hneq
  refine ⟨m,a,D,J,hm,hJ,hneq,hFull,?_,?_,hIdeal,M,hR,hLo,hHi⟩
  · intro e; simp_rw [hX]; exact hInc e
  · simp_rw [hX]; exact hErr
end GeneralMultibrot.ActualALChosenFullDiagram
