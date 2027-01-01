/-
Actual local satellite root count derived from the checked complete
analytic parameter graph, including every nearby nonparent periodic
root. This excludes a second child-return cycle without a schematic
petal count or a black-box bifurcation assumption.
-/
module
public import GeneralMultibrot.UnboundedSatelliteDescent
public import GeneralMultibrot.SatelliteMultiplicityComplete
public import GeneralMultibrot.PowerCovering

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedSatelliteBifurcation GeneralMultibrot.UnboundedSatelliteDescent
open GeneralMultibrot.SatelliteMultiplicity GeneralMultibrot.PowerCovering
namespace GeneralMultibrot.ActualSatelliteLocalRootCount
set_option maxHeartbeats 1700000

/-- One parent phase has at most k nearby nonparent fixed points of
the actual child return, over each same nearby parameter. -/
theorem actual_satellite_local_nonparent_count {d p k:ℕ} (hd:2≤d) (hk:2≤k)
    {r b:ℂ} (hb:ExactPeriodicPoint d r b p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) k) :
    ∃ γ:ℂ→ℂ,γ r=b∧AnalyticAt ℂ γ r ∧
      (∀ᶠ a in 𝓝 r,orbitPoint d a (γ a) p=γ a) ∧
      ∃ V:Set (ℂ × ℂ),V∈𝓝 (r, b) ∧
        ∀ a:ℂ,∀ X:Fin (k+1)→ℂ,
          (∀j,(a,X j)∈V ∧ X j≠γ a ∧ orbitPoint d a (X j) (p*k)=X j)→¬Injective X:=by
  classical
  have hk0:0<k:=by omega
  have hm0:cycleMultiplier d r b p≠0:=hPrim.ne_zero hk0.ne'
  have hm1:cycleMultiplier d r b p≠1:=by
    intro he
    exact (by omega:¬k≤1) (Nat.le_of_dvd one_pos (hPrim.dvd_of_pow_eq_one _ (by rw [pow_one,he])))
  have hmn:‖cycleMultiplier d r b p‖=1:=Complex.norm_eq_one_of_pow_eq_one hPrim.pow_eq_one hk0.ne'
  obtain ⟨γ,hγ0,hγ,hfix⟩:=exists_analytic_periodic_branch hb.periodic.2 hm1
  have hDer:=Levin.nonrepelling_periodic_multiplier_branch_deriv_ne_zero hd hb hγ0 hγ hfix hm0 hm1 hmn.le
  obtain ⟨hl,hh⟩:=actual_satellite_coefficients hd hk hb hPrim
  have hlow:∀ i : ℕ, 2 ≤ i → i ≤ k → movedCoefficient d (p*k) γ i r=0:=by
    intro i hi hik
    unfold movedCoefficient
    rw [hγ0]
    exact hl i hi hik
  have hhigh:movedCoefficient d (p*k) γ (k+1) r≠0:=by unfold movedCoefficient;rw [hγ0];exact hh
  have hroot:(cycleMultiplier d r (γ r) p)^k=1:=by rw [hγ0];exact hPrim.pow_eq_one
  obtain ⟨C,Z,hC,hZ,hC0,hZ0,hGraph,hSame,hRatio,hComplete⟩:=
    actual_satellite_parameter_graph_complete hd hb.1 hk0 hk0 hγ hfix hroot hDer hlow hhigh
  let L:=fun a:ℂ=>cycleMultiplier d a (γ a) p
  let U:Set ℂ:={s|L (C s)^k-1=s^k}
  have hU:U∈𝓝 (0:ℂ):=hGraph.mono fun s hs=>hs.1
  have hCap:=hComplete U hU
  let V:Set (ℂ × ℂ):={v|v.2≠γ v.1 → orbitPoint d v.1 v.2 (p*k)=v.2 → ∃ s∈U,C s=v.1∧Z s=v.2}
  have hV:V∈𝓝 (r, b):=by rw [←hγ0];exact hCap
  refine ⟨γ,hγ0,hγ,hfix,V,hV,?_⟩
  intro a X hX hInj
  have hs:∀j:Fin (k+1),∃s∈U,C s=a∧Z s=X j:=fun j=>(hX j).1 (hX j).2.1 (hX j).2.2
  choose s hsU hsC hsZ using hs
  have hpow:∀j:Fin (k+1),(s j)^k=L a^k-1:=by
    intro j
    have hh:=hsU j
    change L (C (s j))^k-1=(s j)^k at hh
    rw [hsC] at hh
    exact hh.symm
  have hsInj:Injective s:=fun i j he=>hInj (by rw [←hsZ i,←hsZ j,he])
  by_cases hzero:L a^k-1=0
  · have hz:∀j:Fin (k+1),s j=0:=fun j=>eq_zero_of_pow_eq_zero (hzero ▸ hpow j)
    let j₀:Fin (k+1):=⟨0,by omega⟩
    let j₁:Fin (k+1):=⟨1,by omega⟩
    have h:=hsInj ((hz j₀).trans (hz j₁).symm)
    have hh:=congrArg Fin.val h
    simp [j₀,j₁] at hh
  let K:Set ℂ:={v|v^k=L a^k-1}
  have hFin:K.Finite:=powerFiber_finite k hk0 _ hzero
  letI:Fintype K:=hFin.fintype
  let F:Fin (k+1)→K:=fun j=>⟨s j,hpow j⟩
  have hF:Injective F:=fun i j he=>hsInj (congrArg Subtype.val he)
  have hCard:Nat.card K=k:=powerFiber_natCard k hk0 _ hzero
  have hBound:=Fintype.card_le_of_injective F hF
  rw [Fintype.card_fin,←Nat.card_eq_fintype_card,hCard] at hBound
  omega

end GeneralMultibrot.ActualSatelliteLocalRootCount
