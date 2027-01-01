/- Actual-degree adaptation of the Section 18 RootHyp assembly.
Based on Kaarel Kurik MLC/RootActual.lean (Apache-2.0), pinned commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296. The physical root model
and basins have been proved without assuming parameter local connectivity. -/
module
public import GeneralMultibrot.SatelliteActualRootModel
public import GeneralMultibrot.SatelliteTwoCoordsAssembly
public import GeneralMultibrot.ActualRealVisitLimit
public import GeneralMultibrot.VisitsGreenPassage
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.SatelliteTwoCoords
open GeneralMultibrot.UnboundedNearRoot (f Cyc)
open GeneralMultibrot.ElementarySchottkyConsequences
open GeneralMultibrot.SatelliteParabolicDiskModel
namespace GeneralMultibrot.SatelliteActualRootAssembly
variable [Deg:CuspDegree]
variable {C Λ:ℝ}
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

noncomputable def rt (Z:Visits.Sat C Λ):Root:=⟨Z.k,Z.n,Visits.nx Z 0,Z.ψ 1⟩
noncomputable def cm (Z:Visits.Sat C Λ)(m:ℕ):Passage.Comp where
  k:=Z.k
  F:=fun v=>(f (Z.ψ (exp v)))^[Z.n]
  z0:=fun v=>(f (Z.ψ (exp v)))^[m] 0
  zh:=fun v=>(f (Z.ψ (exp v)))^[Visits.nx Z m] 0
  w0:=fun s=>Z.w (m:ℕ) (Visits.br s)
  wh:=fun s=>Z.w ((m:ℕ)+Z.h) (Visits.br s)
  w2h:=fun s=>Z.w ((m:ℕ)+Z.h+Z.h) (Visits.br s)

lemma nm_dvd (Z:Visits.Sat C Λ){nm:ℕ}(hn:Z.n=Z.k*nm) :
    nm ∣ Visits.nx Z 0 := by
  have h1 : (Z.n : ℤ) ∣ (Z.k * Z.h : ℕ) := by exact_mod_cast Z.kh
  have h2 : Z.k * nm ∣ Z.k * Z.h := by rw [← hn]; exact Int.natCast_dvd_natCast.1 h1
  have h3 : nm ∣ Z.h := Nat.dvd_of_mul_dvd_mul_left (by have := Z.two_le; omega) h2
  rw [Visits.nx, zero_add, Nat.dvd_mod_iff (hn ▸ dvd_mul_left _ _)]; exact h3

private lemma pull {κ ι : Type*} {S : ι → Passage.Comp} {r : ℝ} (H : Passage.PassageHyp S r) (g : κ → ι) :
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

/-- Entire Section 18 input for physical satellite cycle data. The exact
parabolic parent cycle and primitive multiplier are the physical root
mark already furnished by named satellite attachment. -/
theorem actual_rootHyp_from_cycles (hC:0<C){ι:Type*}(Z:ι→Visits.Sat C Λ)
    (hcycle:∀ i,∃ p:ℕ, ∃ b:ℂ,(Z i).n=(Z i).k*p ∧
      ExactPeriodicPoint Deg.d ((Z i).ψ 1) b p ∧
      IsPrimitiveRoot (cycleMultiplier Deg.d ((Z i).ψ 1) b p) (Z i).k) :
    RootHyp (fun i=>rt (Z i)) (fun i m=>cm (Z i) m) (Visits.rad Λ) where
  h_pos := fun i => Nat.pos_of_ne_zero (Visits.nx_ne (Z i))
  h_lt := fun i => Visits.nx_lt (Z i) 0
  passage := pull (Visits.passageHyp (ActualRealVisitLimit.actual_real_visit_law hC schottky) hC schottky)
    fun p : {p : ι × ℕ // p.2 < (Z p.1).n} => ⟨Z p.1.1, ⟨p.1.2, p.2⟩⟩
  k_eq := fun _ _=>rfl
  F_root := fun i m => by simp only [cm,rt,Root.F,exp_zero]
  z0_root := fun i m => by simp only [cm,rt,Root.z,exp_zero]
  zh_root := fun i m=>by
    simp only [cm,rt,Root.z,exp_zero,Visits.nx,zero_add,Nat.add_mod_mod]
  w_link := fun i s=>by
    have h1 := (Visits.nx_lt (Z i) 0).le
    obtain ⟨t, ht⟩ := Visits.nx_dvd (Z i) 0
    simp only [cm, rt]
    have e : ((((Z i).n - Visits.nx (Z i) 0 : ℕ) : ℕ) : ℤ) = (Z i).n - Visits.nx (Z i) 0 := by push_cast [h1]; ring
    rw [e]
    refine ⟨congrFun (Cyc.w_congr (Z := (Z i).toCyc) ⟨1 + t, ?_⟩) _, congrFun (Cyc.w_congr (Z := (Z i).toCyc) ⟨1 + t, ?_⟩) _⟩
    · push_cast at ht ⊢; linear_combination ht
    · push_cast at ht ⊢; linear_combination ht
  basins := fun i=>by
    obtain ⟨p,b,hn,hb,hμ⟩:=hcycle i
    have h:=actual_root_basins Deg.hd (Z i).two_le (nm_dvd _ hn) hb hμ
    change Basins ⟨(Z i).k,p*(Z i).k,Visits.nx (Z i) 0,(Z i).ψ 1⟩ at h
    dsimp [rt]
    rwa [hn,mul_comm (Z i).k p]
  lemma_10_2b := fun i=>by
    obtain ⟨p,b,hn,hb,hμ⟩:=hcycle i
    obtain ⟨Φ,hConf,hΦ,hconj⟩:=actual_root_model Deg.hd (Z i).two_le hb hμ
    refine ⟨Φ,?_,hΦ,?_⟩
    · simpa [rt,Root.D,Root.z,f,GeneralMultibrot.FatouComponentCover.fatouComponent] using hConf
    · simpa [rt,Root.F,hn,mul_comm (Z i).k p,f] using hconj

/-- All Section 18 physical root and Julia data used in the
terminal satellite chain hold uniformly for actual satellite families. -/
theorem actual_chains_root_julia (hC:0<C){ι:Type*}(Z:ι→Visits.Sat C Λ)
    (hcycle:∀ i,∃ p:ℕ, ∃ b:ℂ,(Z i).n=(Z i).k*p ∧
      ExactPeriodicPoint Deg.d ((Z i).ψ 1) b p ∧
      IsPrimitiveRoot (cycleMultiplier Deg.d ((Z i).ψ 1) b p) (Z i).k) :
    ∃ aΩ CΩ Y:ℝ,∃ k₀:ℕ,∀ i,k₀≤(Z i).k→
      GeneralMultibrot.SatelliteChains.Root (f (rt (Z i)).c) (rt (Z i)).n
        (cm (Z i) 0).psi (cm (Z i) 0).phi ((rt (Z i)).D 0)
        (fun a r=>Om ((rt (Z i)).D 0) (cm (Z i) 0) a.toNat r) cOm aΩ CΩ Y ∧
      GeneralMultibrot.SatelliteChains.Julia (f (rt (Z i)).c) (rt (Z i)).n
        (cm (Z i) 0).psi ((rt (Z i)).D 0) := by
  have H:=actual_rootHyp_from_cycles hC Z hcycle
  obtain ⟨aΩ,CΩ,Y,k₁,hRoot⟩:=chains_root H actual_riemann_mapping
  obtain ⟨k₂,hJulia⟩:=chains_julia H
  refine ⟨aΩ,CΩ,Y,max k₁ k₂,fun i hi=>⟨hRoot i ((le_max_left _ _).trans hi),?_⟩⟩
  exact hJulia i ((le_max_right _ _).trans hi)
    (isCompact_filledJuliaSet Deg.hd _) (filledJuliaSet_compl_connected Deg.hd _).isPreconnected

end GeneralMultibrot.SatelliteActualRootAssembly
