/- Genuine marked proper filled return in exact power coordinates.
The unique zero is derived solely from the actual physical compact
fiber and the proven outside-to-outside map; the total exponent is
the true exterior fiber cardinal, not an absolute iterate exponent. -/
module
public import GeneralMultibrot.ActualPeriodicPhysicalFullTower
public import GeneralMultibrot.ActualReturnDiskNormalForm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ProperDiskPower
open GeneralMultibrot.PowerCovering GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.BoundedCoverWidth
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

theorem actual_filled_return_power_normal {Y Y' K K':Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K'){F:ℂ→ℂ}{e:ℕ}
    (R:MarkedReturn A B F e){b:ℂ}(hb:b∈K)
    (hUnique:∀z∈K,F z=F b→z=b)
    (C₁:DiskCoordinates A.D (A.H b))
    (C₂:DiskCoordinates B.D (R.G (A.H b))):
    ∃ω:ℂ,‖ω‖=1∧∀z∈ball (0:ℂ) 1,
      C₂.ψ (R.G (C₁.φ z))=ω*z^e:=by
  let D:=ball (0:ℂ) 1
  let g:ℂ→ℂ:=fun z=>C₂.ψ (R.G (C₁.φ z))
  have hbC:A.H b∈A.C:=A.HC ▸ mem_image_of_mem _ hb
  have hbD:A.H b∈A.D:=A.CD hbC
  have hGbC:R.G (A.H b)∈B.C:=R.cap hbC
  have hGbD:R.G (A.H b)∈B.D:=B.CD hGbC
  have hgD:DifferentiableOn ℂ g D:=C₂.ψd.comp (R.diff.comp C₁.φd C₁.φb.mapsTo)
    (R.maps.comp C₁.φb.mapsTo)
  have hgM:MapsTo g D D:=fun z hz=>C₂.ψb.mapsTo (R.maps (C₁.φb.mapsTo hz))
  have hg0:g 0=0:=by dsimp[g];rw [C₁.φ0,C₂.ψ0]
  have hUni:∀z∈D,g z=0→z=0:=by
    intro z hz hzg
    have hzD:=C₁.φb.mapsTo hz
    have hG:R.G (C₁.φ z)=R.G (A.H b):=
      C₂.ψb.injOn (R.maps hzD) hGbD (hzg.trans C₂.ψ0.symm)
    have hzC:C₁.φ z∈A.C:=by
      by_contra hn
      exact (R.ann ⟨hzD,hn⟩).2 (hG.symm ▸ hGbC)
    have hQ:=congrArg B.Q hG
    rw [R.rel _ hzD,R.rel _ hbD,show A.Q (A.H b)=b from A.QH (A.KV hb)] at hQ
    have hEq:A.Q (C₁.φ z)=b:=hUnique _ (A.Qcap.mapsTo hzC) hQ
    have hEq':C₁.φ z=A.H b:=A.Qcap.injOn hzC hbC
      (hEq.trans (show A.Q (A.H b)=b from A.QH (A.KV hb)).symm)
    rw [←C₁.right z hz,hEq',C₁.ψ0]
  have hProper:∀t∈Ioo (0:ℝ) 1,IsCompact (D∩g⁻¹'closedBall 0 t):=by
    intro t ht
    have hSub:closedBall (0:ℂ) t⊆D:=closedBall_subset_ball ht.2
    let K₀:Set B.D:=(fun w:closedBall (0:ℂ) t=>
      (⟨C₂.φ w,C₂.φb.mapsTo (hSub w.2)⟩:B.D)) '' univ
    letI:CompactSpace (closedBall (0:ℂ) t):=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hK₀:IsCompact K₀:=isCompact_univ.image
      (((continuousOn_iff_continuous_domRestrict.1 (C₂.φd.continuousOn.mono hSub))).subtype_mk _)
    let E:Set A.D:=R.maps.restrict ⁻¹' K₀
    have hE:IsCompact E:=R.proper.isCompact_preimage hK₀
    let Q₀:Set ℂ:=((↑):A.D→ℂ) '' E
    have hQ₀:IsCompact Q₀:=hE.image continuous_subtype_val
    have hQ₀D:Q₀⊆A.D:=by rintro _ ⟨v,hv,rfl⟩;exact v.2
    have hEq:C₁.ψ '' Q₀=D∩g⁻¹'closedBall 0 t:=by
      ext z
      constructor
      · rintro ⟨w,⟨v,hv,rfl⟩,rfl⟩
        refine ⟨C₁.ψb.mapsTo v.2,?_⟩
        obtain ⟨u,hu,he⟩:=hv
        have he':C₂.φ u=R.G v:=congrArg Subtype.val he
        change C₂.ψ (R.G (C₁.φ (C₁.ψ v)))∈closedBall 0 t
        rw [C₁.left _ v.2,←he',C₂.right _ (hSub u.2)]
        exact u.2
      · rintro ⟨hz,hzg⟩
        let v:A.D:=⟨C₁.φ z,C₁.φb.mapsTo hz⟩
        have hv:v∈E:=by
          let u:closedBall (0:ℂ) t:=⟨g z,hzg⟩
          exact ⟨u,mem_univ _,Subtype.ext (C₂.left _ (R.maps v.2))⟩
        exact ⟨v,⟨v,hv,rfl⟩,C₁.right z hz⟩
    rw [←hEq]
    exact hQ₀.image_of_continuousOn (C₁.ψd.continuousOn.mono hQ₀D)
  obtain ⟨k,hk,ω,hω,hPow⟩:=proper_disk_single_zero_power hgD hgM hg0 hUni hProper
  let u:ℂ:=((B.h/2:ℝ):ℂ)
  have hu:u∈verticalStrip B.h:=by
    change 0<B.h/2∧B.h/2<B.h
    constructor <;> linarith [B.U.af.h_pos]
  let y:=B.J (annularExp u)
  have hy:y∈B.D\B.C:=B.Jbij.mapsTo (annularExp_maps hu)
  let w:=C₂.ψ y
  have hwD:w∈D:=C₂.ψb.mapsTo hy.1
  have hw0:w≠0:=by
    intro H
    have he:=C₂.ψb.injOn hy.1 hGbD (H.trans C₂.ψ0.symm)
    exact hy.2 (he.symm ▸ hGbC)
  have hω0:ω≠0:=norm_ne_zero_iff.1 (by rw [hω];exact one_ne_zero)
  let S:={z:ℂ|z∈D∧g z=w}
  let T:={z:ℂ|z∈A.D∧R.G z=y}
  have hMap:C₁.φ '' S=T:=by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      refine ⟨C₁.φb.mapsTo hv.1,C₂.ψb.injOn (R.maps (C₁.φb.mapsTo hv.1)) hy.1 hv.2⟩
    · intro hz
      refine ⟨C₁.ψ z,⟨C₁.ψb.mapsTo hz.1,?_⟩,C₁.left z hz.1⟩
      change C₂.ψ (R.G (C₁.φ (C₁.ψ z)))=C₂.ψ y
      rw [C₁.left _ hz.1,hz.2]
  have hSe:S.ncard=e:=by
    rw [←(C₁.φb.injOn.mono (show S⊆D from fun z hz=>hz.1)).ncard_image,hMap]
    exact R.count y hy
  have hEq (z:ℂ):z∈S↔z^k=w/ω:=by
    constructor
    · rintro ⟨hz,hzV⟩
      have H:=hPow hz
      rw [hzV] at H
      exact (eq_div_iff hω0).2 (by rw [mul_comm];exact H.symm)
    · intro H
      have hnorm:‖z‖^k=‖w‖:=by rw [←norm_pow,H,norm_div,hω,div_one]
      have hz:z∈D:=by
        rw [mem_ball_zero_iff]
        by_contra! h
        have hh:=mem_ball_zero_iff.1 hwD
        linarith [one_le_pow₀ h (n:=k)]
      refine ⟨hz,?_⟩
      rw [hPow hz]
      change ω*z^k=w
      rw [H,mul_comm,div_mul_cancel₀ _ hω0]
  have hSk:Nat.card S=k:=(Nat.card_congr (Equiv.subtypeEquivRight hEq)).trans
    (powerFiber_natCard k hk (w/ω) (div_ne_zero hw0 hω0))
  have he:k=e:=by rw [←hSk,Nat.card_coe_set_eq];exact hSe
  exact ⟨ω,hω,fun z hz=>(hPow hz).trans (congrArg (fun m:ℕ=>ω*z^m) he)⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
