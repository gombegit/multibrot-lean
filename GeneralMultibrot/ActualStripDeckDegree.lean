/-
Private general-degree Multibrot. Actual global degree of the
descended annular map of a genuine strip equivalence with positive
deck increment. Every annular fiber, not just a marked small
collar fiber of the physical projection, has exactly e points.
Proof is the exact modulo-e enumeration using the vertical-strip
exponential fibers (no global physical projection injectivity).
-/
module
public import GeneralMultibrot.ActualStripFilledMap

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualClosedAnnularQuotient
open GeneralMultibrot.ActualAnnularInterpolationMap (normalizedLog_open)
open GeneralMultibrot.ActualNormalizedCollarReflection
open GeneralMultibrot.ActualLogCollarCone (annular_period_int)
noncomputable section
namespace GeneralMultibrot.ActualStripDeckDegree
set_option maxHeartbeats 1000000

/-- Finite deck degree of the actual descended full annulus map. -/
theorem actual_annular_deck_degree {h k:ℝ}{T R A:ℂ→ℂ}{e:ℤ}(he:0<e)
    (hTm:MapsTo T (verticalStrip h) (verticalStrip k))
    (hRm:MapsTo R (verticalStrip k) (verticalStrip h))
    (hRT:∀z∈verticalStrip h,R (T z)=z)
    (hTR:∀z∈verticalStrip k,T (R z)=z)
    (hPer:∀z∈verticalStrip h,T (z+I)=T z+(e:ℂ)*I)
    (hEq:∀z∈verticalStrip h,A (annularExp z)=annularExp (T z)):
    ∀w∈roundAnnulus k,{u:ℂ|u∈roundAnnulus h∧A u=w}.ncard=e.toNat:=by
  intro w hw
  let a:=normalizedLog w
  have ha:a∈verticalStrip k:=normalizedLog_open hw
  have haE:annularExp a=w:=annularExp_normalizedLog (norm_pos_iff.mp (zero_lt_one.trans hw.1))
  let z:Fin e.toNat→ℂ:=fun i=>R (a+(i.val:ℂ)*I)
  let v:Fin e.toNat→ℂ:=fun i=>annularExp (z i)
  have hAi(i:Fin e.toNat):a+(i.val:ℂ)*I∈verticalStrip k:=by simpa [verticalStrip] using ha
  have hzi(i:Fin e.toNat):z i∈verticalStrip h:=hRm (hAi i)
  have hTi(i:Fin e.toNat):T (z i)=a+(i.val:ℂ)*I:=hTR _ (hAi i)
  have hV(i:Fin e.toNat):A (v i)=w:=by
    change A (annularExp (z i))=w
    rw [hEq _ (hzi i),hTi i,show (i.val:ℂ)=((i.val:ℤ):ℂ) by simp,annular_period_int,haE]
  have hvI:Injective v:=by
    intro i j heq
    obtain ⟨n,hn⟩:=annularExp_eq_imp_deck heq
    have hC:=congrArg T hn
    rw [hTi j,integer_turn_iteration hPer (hzi i) n,hTi i] at hC
    have hI:=congrArg Complex.im hC
    simp [Complex.mul_im,Complex.mul_re] at hI
    have hE:(j.val:ℤ)=(i.val:ℤ)+n*e:=by
      exact_mod_cast (show (j.val:ℝ)=(i.val:ℝ)+(n:ℝ)*(e:ℝ) from by linarith)
    have hi0:(0:ℤ)≤(i.val:ℤ):=by omega
    have hj0:(0:ℤ)≤(j.val:ℤ):=by omega
    have hi:(i.val:ℤ)<e:=by omega
    have hj:(j.val:ℤ)<e:=by omega
    have hm:=congrArg (fun n:ℤ=>n%e) hE
    rw [Int.add_mul_emod_self_right,Int.emod_eq_of_lt hi0 hi,Int.emod_eq_of_lt hj0 hj] at hm
    exact Fin.ext (by omega)
  have hvFull:range v={u:ℂ|u∈roundAnnulus h∧A u=w}:=by
    ext u;constructor
    · rintro ⟨i,rfl⟩
      exact ⟨annularExp_maps (hzi i),hV i⟩
    · rintro ⟨hu,huEq⟩
      let s:=normalizedLog u
      have hs:s∈verticalStrip h:=normalizedLog_open hu
      have hsE:annularExp s=u:=annularExp_normalizedLog (norm_pos_iff.mp (zero_lt_one.trans hu.1))
      have hTe:annularExp a=annularExp (T s):=by rw [←hEq _ hs,hsE,huEq,haE]
      obtain ⟨n,hn⟩:=annularExp_eq_imp_deck hTe
      have hmod0:0≤n%e:=Int.emod_nonneg _ he.ne'
      have hmode:n%e<e:=Int.emod_lt_of_pos _ he
      let i:Fin e.toNat:=⟨(n%e).toNat,by omega⟩
      let l:ℤ:=n/e
      have hIndex:(i.val:ℤ)+l*e=n:=by dsimp [i,l];rw [Int.toNat_of_nonneg hmod0];exact Int.emod_add_ediv_mul n e
      have hShift:z i+(l:ℂ)*I∈verticalStrip h:=strip_add_deck_mem (hzi i) l
      have hLift:T s=T (z i+(l:ℂ)*I):=by
        rw [hn,integer_turn_iteration hPer (hzi i) l,hTi i]
        have hC:=congrArg (fun n:ℤ=>(n:ℂ)) hIndex
        push_cast at hC
        linear_combination -I*hC
      have hS:=congrArg R hLift
      rw [hRT _ hs,hRT _ hShift] at hS
      refine ⟨i,?_⟩
      rw [←hsE,hS,annular_period_int]
  rw [←hvFull,Set.ncard_range_of_injective hvI]
  simp

/-- The actual filled map has the same exact degree at EVERY
point outside the designated target compact mark. Inner points
cannot introduce an additional exterior preimage because the
actual compact marks map to one another. -/
theorem actual_filled_degree_of_annular_marking {D D' C C':Set ℂ}{J J' G A:ℂ→ℂ}{h k:ℝ}{e:ℕ}
    (hGC:MapsTo G C C')
    (hJ:BijOn J (roundAnnulus h) (D\C))
    (hJ':BijOn J' (roundAnnulus k) (D'\C'))
    (hA:MapsTo A (roundAnnulus h) (roundAnnulus k))
    (hRel:∀z∈roundAnnulus h,G (J z)=J' (A z))
    (hDeg:∀w∈roundAnnulus k,{u:ℂ|u∈roundAnnulus h∧A u=w}.ncard=e):
    ∀w∈D'\C',{z:ℂ|z∈D∧G z=w}.ncard=e:=by
  intro w hw
  obtain ⟨v,hv,rfl⟩:=hJ'.surjOn hw
  let L:Set ℂ:={u:ℂ|u∈roundAnnulus h∧A u=v}
  have hEq:J '' L={z:ℂ|z∈D∧G z=J' v}:=by
    ext z;constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨(hJ.mapsTo hu.1).1,(hRel u hu.1).trans (congrArg J' hu.2)⟩
    · rintro ⟨hz,hG⟩
      have hzC:z∉C:=fun hc=>hw.2 (hG ▸ hGC hc)
      obtain ⟨u,hu,rfl⟩:=hJ.surjOn ⟨hz,hzC⟩
      refine ⟨u,⟨hu,?_⟩,rfl⟩
      exact hJ'.injOn (hA hu) hv ((hRel u hu).symm.trans hG)
  rw [←hEq,(hJ.injOn.mono (show L⊆roundAnnulus h from fun _ hw=>hw.1)).ncard_image]
  exact hDeg v hv

end GeneralMultibrot.ActualStripDeckDegree
