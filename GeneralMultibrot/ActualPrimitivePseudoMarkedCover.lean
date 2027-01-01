/-
SPDX-License-Identifier: Apache-2.0
Actual marked regular cover and chosen common physical sheet base.
This records only the outer physical domain and its phase containment;
the actual local rank and global monodromy are derived.
-/
module
public import GeneralMultibrot.ActualPrimitivePseudoDiskFibers
public import GeneralMultibrot.ActualPrimitivePseudoCriticalValues
public import GeneralMultibrot.PrimitiveLocalGeneratorIndex

@[expose] public section
open Set Topology Function Filter
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPrimitivePseudoRegularCover GeneralMultibrot.ActualPrimitivePseudoCoreParts
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitiveFinitePunctureRank
open GeneralMultibrot.ActualMonodromyQA GeneralMultibrot.PrimitiveActualLocalMonodromy
open GeneralMultibrot.ActualPrimitivePseudoCriticalValues GeneralMultibrot.PrimitiveLocalGeneratorIndex
open GeneralMultibrot.RouteOrder GeneralMultibrot.RoutePunct
open scoped Classical
namespace GeneralMultibrot.ActualPrimitivePseudoMarkedCover
noncomputable section
set_option maxHeartbeats 3000000

variable {d p τ : ℕ} [NeZero p] {c : ℂ}{φ:ℂ≃ₜℂ} (M : PseudoMarked d p c φ)
local notation "F" => (criticalIter d c∘φ)

structure Outer where
  β : NoWanderingDomains.BeltramiCoeff
  qc : NoWanderingDomains.IsQCAnalytic φ β
  U : Set ℂ
  Uopen : IsOpen U
  Ubounded : Bornology.IsBounded U
  Uconn : IsConnected U
  Ufull : IsPreconnected Uᶜ
  inside : ∀ i,M.B i⊆U

variable {M} (O : Outer M)
local notation "n" => τ*p
abbrev X := O.U \ actualPseudoValues F n
abbrev E := F^[n] ⁻¹' (X (τ:=τ) O)
def π : E (τ:=τ) O → X (τ:=τ) O := fun z=>⟨F^[n] z,z.2⟩

/-- Actual orbit marking gives exactly the phase membership needed
for the local critical value bound. -/
theorem crit_phase (k : ℕ) : F^[k+1] 0∈M.B ((k:ZMod p)+1) := by
  have h := M.core_pre (k+1) 0 M.zero
  change F^[k+1] 0∈M.B ((k:ZMod p)+1)
  simpa only [PseudoMarked.pre,mem_preimage,zero_add,Nat.cast_succ] using h

theorem crit_in_outer (k : ℕ) : F^[k] 0∈O.U := O.inside _ (M.core_pre k 0 M.zero)

def C (i : ZMod p) : Set (X (τ:=τ) O) := {x | (x:ℂ)∈M.B i}

theorem Copen (i : ZMod p) : IsOpen (C (τ:=τ) O i) :=
  (M.Bopen i).preimage continuous_subtype_val

/-- Exact physical re-association of the two subtype levels; no change
to either the punctured local domain or its branch set. -/
def Cphysical (i : ZMod p) :
    ↥(M.B i \ actualPseudoValues F n) ≃ₜ ↥(C (τ:=τ) O i) where
  toFun x := ⟨⟨x.val,O.inside i x.2.1,x.2.2⟩,x.2.1⟩
  invFun x := ⟨x.val.val,x.2,x.val.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The actual punctured local region has fundamental group generated
by at most τ loops, including all degrees d. -/
theorem localRank (i : ZMod p) : Gen τ ↥(C (τ:=τ) O i) := by
  have hc : IsConnected (M.B i) :=
    ⟨(M.Kconn i).nonempty.mono (M.Ksub i),M.Bconn i⟩
  have hCrit := actual_pseudo_critical_values_per_phase (τ:=τ) (Nat.pos_of_ne_zero (NeZero.ne p))
    F M.B M.Bdisj (fun k _=>crit_phase (M:=M) k) i
  exact gen_homeo (Cphysical (τ:=τ) O i)
    (actual_full_punctured_rank (M.Bopen i) hc (M.Bbounded i) (M.Bfull i) hCrit)

theorem XpathConnected : PathConnectedSpace (X (τ:=τ) O) :=
  isPathConnected_iff_pathConnectedSpace.1 (actual_full_remove_finite_pathconnected O.Uopen
    O.Uconn O.Ubounded O.Ufull ((Set.finite_Icc 1 n).image _))

theorem EpathConnected (hd : 2≤d) : PathConnectedSpace (E (τ:=τ) O) :=
  by
    obtain ⟨hV,hVc,hVb,hVf⟩:=actual_pseudo_full_preimage_geometry hd M.φ0 O.Uopen O.Uconn O.Ubounded O.Ufull n
      (fun z hz=>by obtain ⟨k,hk,rfl⟩:=hz;exact crit_in_outer O k)
    have hFin:=actual_pseudo_finite_for_parts (c:=c) (φ:=φ) (by omega:0<d) n ((Set.finite_Icc 1 n).image (fun k:ℕ=>F^[k] 0))
    exact isPathConnected_iff_pathConnectedSpace.1 (actual_full_remove_finite_pathconnected hV hVc hVb hVf hFin)

theorem covered (hd : 2≤d) : IsCoveringMap (π (τ:=τ) O) :=
  ((actual_pseudo_regular_cover (by omega:0<d) O.qc M.φ0 n).mono
    (show X (τ:=τ) O⊆(actualPseudoValues F n)ᶜ from fun _ hz=>hz.2)).isCoveringMap_restrictPreimage

def localPoint (i : ZMod p) : ↥(C (τ:=τ) O i) := by
  letI := (localRank (τ:=τ) O i).1
  exact Classical.choice inferInstance

def commonPoint : X (τ:=τ) O := localPoint (τ:=τ) O 0

def localPath (i : ZMod p) : Path.Homotopic.Quotient (commonPoint (τ:=τ) O)
    (localPoint (τ:=τ) O i : X (τ:=τ) O) := by
  letI := XpathConnected (τ:=τ) O
  exact Path.Homotopic.Quotient.mk ((PathConnectedSpace.joined _ _).somePath)

abbrev Sheet := (π (τ:=τ) O) ⁻¹' {commonPoint (τ:=τ) O}

def localGroup (hd : 2≤d) (i : ZMod p) : Subgroup (Equiv.Perm ↥(Sheet (τ:=τ) O)) :=
  commonLocal (covered (τ:=τ) O hd) (localPoint (τ:=τ) O i) (localPath (τ:=τ) O i)

def globalGroup (hd : 2≤d) : Subgroup (Equiv.Perm ↥(Sheet (τ:=τ) O)) :=
  monodromyGroup (covered (τ:=τ) O hd) (commonPoint (τ:=τ) O)

theorem local_generators (hd : 2≤d) (i : ZMod p) :
    ∃ L : Finset (Equiv.Perm ↥(Sheet (τ:=τ) O)),L.card≤τ ∧
      Subgroup.closure (↑L : Set (Equiv.Perm ↥(Sheet (τ:=τ) O)))=localGroup O hd i ∧
      ∀ g∈L,g∈globalGroup (τ:=τ) O hd :=
  common_generators_of_actual_rank (covered (τ:=τ) O hd) (localRank (τ:=τ) O i)
    (localPoint (τ:=τ) O i) (localPath (τ:=τ) O i)

def loops (hd : 2≤d) (i : ZMod p) : Finset (Equiv.Perm ↥(Sheet (τ:=τ) O)) :=
  (local_generators O hd i).choose

theorem loops_rank (hd : 2≤d) (i : ZMod p) :
    (loops (τ:=τ) O hd i).card≤τ := (local_generators O hd i).choose_spec.1

theorem loops_group (hd : 2≤d) (i : ZMod p) :
    Subgroup.closure (↑(loops (τ:=τ) O hd i) : Set (Equiv.Perm ↥(Sheet (τ:=τ) O)))=localGroup O hd i :=
  (local_generators O hd i).choose_spec.2.1

theorem loops_mem (hd : 2≤d) (i : ZMod p) :
    ∀ g∈loops (τ:=τ) O hd i,g∈globalGroup (τ:=τ) O hd :=
  (local_generators O hd i).choose_spec.2.2

theorem global_trans (hd : 2≤d) (a b : Sheet (τ:=τ) O) :
    ∃ g∈globalGroup (τ:=τ) O hd,g a=b := by
  letI := EpathConnected (τ:=τ) O hd
  exact actual_global_transitive (covered (τ:=τ) O hd) (commonPoint (τ:=τ) O) a b

theorem sheet_finite (hd : 2≤d) : Finite ↥(Sheet (τ:=τ) O) := by
  let T : Set ℂ := {z | F^[n] z = (commonPoint (τ:=τ) O:ℂ)}
  have hf : T.Finite := actual_pseudo_finite_for_parts (by omega:0<d) n (finite_singleton _)
  letI := hf.to_subtype
  let e : ↥(Sheet (τ:=τ) O)→T := fun z=>⟨(z.val:ℂ),congrArg Subtype.val z.2⟩
  apply Finite.of_injective e
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : T=>z.val) h

end
end GeneralMultibrot.ActualPrimitivePseudoMarkedCover
