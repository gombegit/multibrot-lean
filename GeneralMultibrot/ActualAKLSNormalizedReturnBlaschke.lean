/- Exact degree-general normalized disk maps in the moving orbit
coordinates of an actual (not necessarily trapped) favorite
return. The critical point coordinate u determines the Blaschke
normal form up to a unit dth-root phase. -/
module
public import GeneralMultibrot.ActualAKLSReturnDiskPower
public import GeneralMultibrot.ActualAKLSBlaschkeCollar
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualAKLSReturnDiskPower GeneralMultibrot.UnboundedA2
open GeneralMultibrot.ActualAKLSBlaschkeCollar
namespace GeneralMultibrot.ActualAKLSNormalizedReturnBlaschke
set_option maxHeartbeats 4500000

lemma disk_coordinates_transition {U:Set ℂ}{a b:ℂ}
    (D:DiskCoordinates U a)(E:DiskCoordinates U b):
    Aut (E.ψ∘D.φ) (D.ψ∘E.φ):=by
  refine ⟨E.ψd.comp D.φd D.φb.mapsTo, E.ψb.mapsTo.comp D.φb.mapsTo,
    D.ψd.comp E.φd E.φb.mapsTo,D.ψb.mapsTo.comp E.φb.mapsTo,?_,?_⟩
  · intro z hz
    simp only [Function.comp_apply,E.left _ (D.φb.mapsTo hz),D.right z hz]
  · intro z hz
    simp only [Function.comp_apply,D.left _ (E.φb.mapsTo hz),E.right z hz]

lemma disk_aut_eq_pick_at_zero {g h:ℂ→ℂ}(hAut:Aut g h)
    {u:ℂ}(hu:‖u‖ < 1)(hu0:g u=0):
    ∃κ:ℂ,‖κ‖=1∧∀z∈ball (0:ℂ) 1,g z=κ*Pick.φ u z:=by
  let F:=g∘Pick.φ (-u)
  let Fi:=Pick.φ u∘h
  have hm:MapsTo (Pick.φ u) (ball (0:ℂ) 1) (ball 0 1):=
    fun z hz=>mem_ball_zero_iff.2 (Pick.φ_lt hu (mem_ball_zero_iff.1 hz))
  have hm':MapsTo (Pick.φ (-u)) (ball (0:ℂ) 1) (ball 0 1):=
    fun z hz=>mem_ball_zero_iff.2 (Pick.φ_lt (by rwa [norm_neg]) (mem_ball_zero_iff.1 hz))
  have hIn(z:ℂ)(hz:z∈ball (0:ℂ) 1):Pick.φ u (Pick.φ (-u) z)=z:=by
    simpa only [neg_neg] using Pick.φ_neg (a:=-u) (by rwa [norm_neg]) (mem_ball_zero_iff.1 hz)
  have hAut':Aut F Fi:=by
    refine ⟨hAut.diff.comp (Pick.φ_diff (by rwa [norm_neg])) hm',
      hAut.maps.comp hm',(Pick.φ_diff hu).comp hAut.diff' hAut.maps',
      hm.comp hAut.maps',?_,?_⟩
    · intro z hz
      change Pick.φ u (h (g (Pick.φ (-u) z)))=z
      rw [hAut.left _ (hm' hz),hIn z hz]
    · intro z hz
      change g (Pick.φ (-u) (Pick.φ u (h z)))=z
      rw [Pick.φ_neg hu (mem_ball_zero_iff.1 (hAut.maps' hz)),hAut.right z hz]
  have hF0:F 0=0:=by change g (Pick.φ (-u) 0)=0;rw [show Pick.φ (-u) 0=u by simp [Pick.φ],hu0]
  obtain ⟨κ,hκ,hForm⟩:=hAut'.formula
  refine ⟨κ,hκ,?_⟩
  intro z hz
  have he:=hForm (Pick.φ u z) (hm hz)
  simp only [hF0,map_zero,zero_mul,add_zero,mul_one] at he
  change g (Pick.φ (-u) (Pick.φ u z))=κ*Pick.φ u z at he
  rwa [Pick.φ_neg hu (mem_ball_zero_iff.1 hz)] at he

lemma pick_rotation {lam:ℂ}(hlam:‖lam‖=1)(a z:ℂ):
    Pick.φ (lam*a) (lam*z)=lam*Pick.φ a z:=by
  have he:conj lam*lam=1:=by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hlam]
    norm_num
  unfold Pick.φ
  rw [map_mul]
  have hDen:1-(conj lam*conj a)*(lam*z)=1-conj a*z:=by
    calc
      _=1-(conj lam*lam)*(conj a*z):=by ring
      _=_:=by rw [he,one_mul]
  rw [hDen,←mul_sub,mul_div_assoc]

theorem actual_marked_return_Blaschke {d n:ℕ}(hd:2 ≤ d)(hn:0 < n)
    {c:ℂ}(L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n])⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:Bornology.IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀i:ℕ,0 < i→i < n→(criticalIter d c)^[i] z ≠ 0)
    (h0:(0:ℂ)∈L.U){v:ℂ}
    (D₁:DiskCoordinates L.U v)(D₂:DiskCoordinates L.V ((criticalIter d c)^[n] v)):
    let u:=D₁.ψ 0
    ∃η:ℂ,‖η‖=1∧∀z∈ball (0:ℂ) 1,
      D₂.ψ ((criticalIter d c)^[n] (D₁.φ z))=markedBlaschke d u η z:=by
  let F:=(criticalIter d c)^[n]
  let u:=D₁.ψ 0
  have hu:‖u‖ < 1:=mem_ball_zero_iff.1 (D₁.ψb.mapsTo h0)
  obtain ⟨C₁,C₂,ω,hω,hPower⟩:=actual_untrapped_little_return_disk_power hd hn L hU hVc hVb hVf hSkip h0
  let A:=C₁.ψ∘D₁.φ
  let Ai:=D₁.ψ∘C₁.φ
  let B:=D₂.ψ∘C₂.φ
  let Bi:=C₂.ψ∘D₂.φ
  have hA:Aut A Ai:=disk_coordinates_transition D₁ C₁
  have hB:Aut B Bi:=disk_coordinates_transition C₂ D₂
  have hAu:A u=0:=by
    change C₁.ψ (D₁.φ (D₁.ψ 0))=0
    rw [D₁.left 0 h0,C₁.ψ0]
  obtain ⟨κ,hκ,hAeq⟩:=disk_aut_eq_pick_at_zero hA hu hAu
  let lam:=ω*κ^d
  have hlam:‖lam‖=1:=by dsimp [lam];rw [norm_mul,norm_pow,hω,hκ,one_pow,mul_one]
  have hG(z:ℂ)(hz:z∈ball (0:ℂ) 1):
      D₂.ψ (F (D₁.φ z))=B (ω*(A z)^d):=by
    have hn:=hPower (A z) (hA.maps hz)
    have hE:C₁.φ (A z)=D₁.φ z:=C₁.left _ (D₁.φb.mapsTo hz)
    rw [hE] at hn
    change D₂.ψ (F (D₁.φ z))=D₂.ψ (C₂.φ (ω*(A z)^d))
    rw [←hn,C₂.left _ (L.maps (D₁.φb.mapsTo hz))]
  have hBzero:B (lam*(-u)^d)=0:=by
    have h:=hG 0 (mem_ball_self one_pos)
    rw [D₁.φ0,D₂.ψ0,hAeq 0 (mem_ball_self one_pos)] at h
    have h0':Pick.φ u 0=-u:=by simp [Pick.φ]
    rw [h0',mul_pow] at h
    change B (ω*κ^d*(-u)^d)=0
    exact (by simpa only [mul_assoc] using h.symm)
  have hP:‖lam*(-u)^d‖ < 1:=by
    rw [norm_mul,hlam,one_mul,norm_pow,norm_neg]
    exact pow_lt_one₀ (norm_nonneg _) hu (by omega)
  obtain ⟨ν,hν,hBeq⟩:=disk_aut_eq_pick_at_zero hB hP hBzero
  obtain ⟨η,hη⟩:=IsAlgClosed.exists_pow_nat_eq (ν*lam) (by omega:0 < d)
  have hηN:‖η‖^d=1:=by rw [←norm_pow,hη,norm_mul,hν,hlam,one_mul]
  have hη1:‖η‖=1:=by
    rcases lt_trichotomy ‖η‖ 1 with h|h|h
    · exact False.elim (ne_of_lt (pow_lt_one₀ (norm_nonneg _) h (by omega:d ≠ 0)) hηN)
    · exact h
    · exact False.elim (ne_of_gt (one_lt_pow₀ h (by omega:d ≠ 0)) hηN)
  refine ⟨η,hη1,?_⟩
  intro z hz
  have hAux:ω*(A z)^d=lam*(Pick.φ u z)^d:=by rw [hAeq z hz,mul_pow];dsimp [lam];ring
  have hAz:lam*(Pick.φ u z)^d∈ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff,norm_mul,hlam,one_mul,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (Pick.φ_lt hu (mem_ball_zero_iff.1 hz)) (by omega)
  rw [hG z hz,hAux,hBeq _ hAz,pick_rotation hlam]
  unfold markedBlaschke
  rw [hη]
  ring

end GeneralMultibrot.ActualAKLSNormalizedReturnBlaschke
