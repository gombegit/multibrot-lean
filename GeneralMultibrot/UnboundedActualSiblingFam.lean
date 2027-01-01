/- Actual named family adaptor for SiblingPassage; the only extra inputs are explicit record denominator, characteristic shortest-arc marking, U and genuine actual Entry. The canonical logarithmic Böttcher maps and real phase visit law are derived, not premises. -/
module
public import GeneralMultibrot.UnboundedSiblingModel
public import GeneralMultibrot.ParamRayConnector
public import GeneralMultibrot.ActualRealVisitLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSiblingFam
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.SibP
open GeneralMultibrot.UnboundedSiblingAnglesGeneral (theta characteristic_residue_nonzero)
open GeneralMultibrot.ParamRays (Full Par Wk dp)
open GeneralMultibrot.UnboundedNearRoot (f Cyc)
open GeneralMultibrot.UnboundedNearRoot.Cyc (Entry HasGreen)
open GeneralMultibrot.Visits (rad br uu ee nx)
open GeneralMultibrot.SatelliteChains (UU ll JJ)
open ElementarySchottkyConsequences
variable [Deg : CuspDegree]
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable {C Λ : ℝ}

/-- The characteristic pair and record denominator for the actual named Full. -/
structure Data (X : Full C Λ) where
  p : ℕ
  q : ℕ
  A : ℤ
  B : ℤ
  AB : A<B
  width : (B:ℝ)-A<(Deg.d:ℝ)^X.n-1
  residue : ¬(Deg.d:ℤ)∣B-A
  q2 : 2≤q
  kq : q^2≤X.k
  Ueq : X.U=UU p
  -- The actual right characteristic endpoint need not equal the first neighboring word for d>2.
  wake : ∃ (Φ:ℂ→ℂ) (a:ℂ) (β:ℝ),Par X Φ (theta Deg.d X.n A) β ∧ Wk X Φ (theta Deg.d X.n A) β a

/-- Extract the endpoint-pair family. It is not asserted that the right endpoint is the branch-one word for degree >2; use data_of_neighbor for the true sibling. -/
theorem data_of_par {X : Full C Λ} {Φ : ℂ→ℂ} {a:ℂ} {α β:ℝ} (P:Par X Φ α β) (W : Wk X Φ α β a)
    {p q:ℕ} (hq:2≤q) (hk:q^2≤X.k) (hU:X.U=UU p)
    (hshort : ∀ m : ℤ,(Deg.d:ℝ)^(X.n-1)*β-(Deg.d:ℝ)^(X.n-1)*α≠m→
      β-α≤|(Deg.d:ℝ)^(X.n-1)*β-(Deg.d:ℝ)^(X.n-1)*α-m|) :
    Nonempty (Data X) := by
  obtain ⟨A,hA⟩:=P.per₀
  obtain ⟨B,hB⟩:=P.per₁
  have hn:=X.Y.n_pos
  have hp : 0<(Deg.d:ℝ)^X.n-1 := sub_pos.2 (one_lt_pow₀ (by exact_mod_cast (show 1<Deg.d by have:=Deg.hd;omega)) (Nat.ne_of_gt (show 0<X.n from X.Y.n_pos)))
  have hα : theta Deg.d X.n A=α := by rw [theta,div_eq_iff hp.ne'];linear_combination -hA
  have hβ : theta Deg.d X.n B=β := by rw [theta,div_eq_iff hp.ne'];linear_combination -hB
  have hAB : A<B := by
    have h := mul_lt_mul_of_pos_left P.lt hp
    rw [hA,hB] at h
    exact_mod_cast h
  have hWidth : (B:ℝ)-A<(Deg.d:ℝ)^X.n-1 := by
    rw [←hA,←hB,←mul_sub]
    have h : β-α<1 := by linarith [P.width_lt]
    exact (mul_lt_iff_lt_one_right hp).2 h
  have hR := characteristic_residue_nonzero Deg.hd (by omega : 0<X.n) hAB (by simpa [hα,hβ] using hshort)
  refine ⟨⟨p,q,A,B,hAB,hWidth,hR,hq,hk,hU,Φ,a,β,?_⟩⟩
  rw [hα]
  exact ⟨P,W⟩

/-- Actual sibling record with a separately verified first-neighbor digit B.
Only the parent's true left characteristic angle enters the physical w profile. -/
theorem data_of_neighbor {X : Full C Λ} {Φ : ℂ→ℂ} {a:ℂ} {α β:ℝ}
    (P:Par X Φ α β) (W:Wk X Φ α β a) {p q:ℕ} (hq:2≤q) (hk:q^2≤X.k) (hU:X.U=UU p)
    {A B:ℤ} (hA:theta Deg.d X.n A=α) (hAB:A<B)
    (hWidth:(B:ℝ)-A<(Deg.d:ℝ)^X.n-1) (hRes:¬(Deg.d:ℤ)∣B-A) : Nonempty (Data X) := by
  refine ⟨⟨p,q,A,B,hAB,hWidth,hRes,hq,hk,hU,Φ,a,β,?_⟩⟩
  rw [hA]
  exact ⟨P,W⟩

noncomputable def Data.toRec {X : Full C Λ} (W : Data X) : Rec where
  k := X.k
  n := X.n
  h := nx X.Y 0
  p := W.p
  q := W.q
  A := W.A
  B := W.B
  c := fun v => X.Y.ψ (exp v)
  w0 := fun s => X.Y.w ((0 : ℕ) : ℤ) (br s)
  wh := fun s => X.Y.w (((0 : ℕ) : ℤ) + X.Y.h) (br s)
  w2h := fun s => X.Y.w (((0 : ℕ) : ℤ) + X.Y.h + X.Y.h) (br s)
  Bo := X.B
  G := X.G

lemma Data.toRec_comp {X : Full C Λ} (W : Data X) : W.toRec.comp = Visits.comp ⟨X.Y, 0, X.Y.n_pos⟩ := rfl
lemma k_le_n (Z : Cyc C Λ) : Z.k≤Z.n := by
  by_contra! h
  exact Z.ord Z.n Z.n_pos h ⟨(Z.h:ℤ), rfl⟩
lemma pull {κ ι : Type*} {S : ι → Passage.Comp} {r : ℝ} (H : Passage.PassageHyp S r) (g : κ → ι) :
    Passage.PassageHyp (fun i => S (g i)) r where
  r_pos := H.r_pos
  analytic := fun i => H.analytic (g i)
  analytic_z0 := fun i => H.analytic_z0 (g i)
  analytic_zh := fun i => H.analytic_zh (g i)
  fixed := fun i => H.fixed (g i)
  mult := fun i => H.mult (g i)
  d0_ne := fun i => H.d0_ne (g i)
  lemma_16_4 := fun ε h h' => by
    obtain ⟨a, b, h1⟩ := H.lemma_16_4 ε h h'; exact ⟨a, b, fun i => h1 (g i)⟩
  prop_15_5b := fun δ h => by
    obtain ⟨a, b, h0, h1⟩ := H.prop_15_5b δ h; exact ⟨a, b, h0, fun i => h1 (g i)⟩
  prop_15_6a := fun A δ h => by
    obtain ⟨a, b, h0, h1⟩ := H.prop_15_6a A δ h; exact ⟨a, b, h0, fun i => h1 (g i)⟩
  prop_16_3 := fun K h h' r' h2 h3 δ h4 => by
    obtain ⟨a, b, h1⟩ := H.prop_16_3 K h h' r' h2 h3 δ h4; exact ⟨a, b, fun i => h1 (g i)⟩

/-- **The hypotheses `SibP.Fam` of Sections 19 and 20 hold for every family of components with the data `Sb`**: they are Lemma 16.4,
Propositions 16.5(a), 17.10, 17.12 and 14.1(a), proved in `Visits`, `ParamRays`, `SiblingAngles`. -/
theorem actual_fam {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hC : 0 < C) (hE : Entry 𝓒) {ι : Type*} {X : ι → Full C Λ}
    (hX : ∀ i, (X i).sat ∈ 𝓒) (W : ∀ i, Data (X i)) : Fam (fun i => (W i).toRec) (rad Λ) where
  pass := pull (Visits.passageHyp (C := C) (Λ := Λ) (ActualRealVisitLimit.actual_real_visit_law hC schottky) hC schottky) fun i => ⟨(X i).Y, 0, (X i).Y.n_pos⟩
  kn := fun i => k_le_n (X i).Y.toCyc
  hn := fun i => (X i).Y.n_pos
  hAB := fun i => (W i).AB
  hB := fun i => (W i).width
  odd := fun i => (W i).residue
  actualBo := fun _ _ => rfl
  actualG := fun _ _ => rfl
  q2 := fun i => (W i).q2
  kq := fun i => (W i).kq
  bot := fun i v hv => (X i).bot v hv
  h164 := fun ε h h' => by
    obtain ⟨k₁, J₁, C₁, H⟩ := Visits.lemma_16_4 (C := C) (Λ := Λ) (ActualRealVisitLimit.actual_real_visit_law hC schottky) hC schottky h h'
    obtain ⟨J₂, hJ₂, h2⟩ := Visits.small_v (Visits.rad_pos (Λ := Λ))
    refine ⟨k₁, max J₁ J₂, C₁, fun i hk J hJ v hv => ?_⟩
    obtain ⟨a1, a2⟩ := H (X i).Y hk J ((le_max_left _ _).trans hJ) v hv
    have hvr := h2 J ((le_max_right _ _).trans hJ) v (by linarith)
    exact ⟨fun a ha b hb hab => a1 ha hb hab, a2 _ rfl⟩
  h165 := fun ε h h' R δ hδ => by
    obtain ⟨k₁, J₁, hJ₁, H⟩ := Visits.prop_16_5_a (C := C) (Λ := Λ) (ActualRealVisitLimit.actual_real_visit_law hC schottky) hC schottky h h' R hδ
    refine ⟨k₁, J₁, fun i hk J hJ v hv i₀ hi => ?_⟩
    obtain ⟨-, a1, a2⟩ := H (X i).Y hk J hJ v hv i₀ hi
    have e1 : (W i).toRec.z v (J * (W i).toRec.n + i₀) = uu (X i).Y J i₀ v := rfl
    have e2 : (W i).toRec.z v (J * (W i).toRec.n + (i₀ + (W i).toRec.h) % (W i).toRec.n) = uu (X i).Y J (nx (X i).Y i₀) v := by
      show (f _)^[J * (X i).Y.n + (i₀ + (0 + (X i).Y.h) % (X i).Y.n) % (X i).Y.n] 0 = (f _)^[J * (X i).Y.n + (i₀ + (X i).Y.h) % (X i).Y.n] 0
      rw [zero_add, Nat.add_mod_mod]; rfl
    simp only [e1, e2]
    refine ⟨a1, fun x hx => ?_⟩
    have h3 := (a2 x hx).1
    have e3 : ((W i).toRec.F v (uu (X i).Y J i₀ v + (uu (X i).Y J (nx (X i).Y i₀) v - uu (X i).Y J i₀ v) * x)
        - (uu (X i).Y J i₀ v + (uu (X i).Y J (nx (X i).Y i₀) v - uu (X i).Y J i₀ v) * x)) / (uu (X i).Y J (nx (X i).Y i₀) v - uu (X i).Y J i₀ v)
        = Visits.rc (X i).Y J i₀ v x - x := by
      have a1' : uu (X i).Y J (nx (X i).Y i₀) v - uu (X i).Y J i₀ v ≠ 0 := a1
      rw [Visits.rc, ee, eq_sub_iff_add_eq, div_add' _ _ _ a1']
      congr 1
      show (f ((X i).Y.ψ (exp v)))^[(X i).Y.n] _ - _ + _ = _
      ring
    rw [e3]; exact h3
  h1710 := fun K hK hKD δ hδ => by
    obtain ⟨k₀, K₀, H⟩ := ParamRays.Full.h1710 (ActualRealVisitLimit.actual_real_visit_law hC schottky) hC schottky hE K hK hKD δ hδ
    refine ⟨k₀, K₀, fun i hk J hJ s v hv => ?_⟩
    obtain ⟨Φ, a, β, P, Wa⟩ := (W i).wake
    exact H (X i) (hX i) hk Φ _ _ a P Wa J (by rw [(W i).Ueq]; exact hJ) s v hv

/-! ## The position of `ζ_j(s)` -/


end GeneralMultibrot.ActualSiblingFam
