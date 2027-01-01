/- Genuine bounded canonical end system of a whole-plane finite
compact-hole complement. The radial compression fixes the topology:
it is a homeomorphism onto the disk, not a restriction of the original
homotopy to an arbitrary bounded region. Thus even global ordinary
homotopies with uncontrolled excursions remain usable. -/
module
public import GeneralMultibrot.CanonicalActualPhysicalDiagram
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.Ball.Exterior
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric Bornology
open scoped Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualPrimitivePeripheralCompressedSystem
set_option maxHeartbeats 2400000
local notation "B" => ball (0:ℂ) 1
def e : ℂ ≃ₜ B := Homeomorph.unitBall
def C (z:ℂ):ℂ:=(e z:ℂ)
def E (z:ℂ):ℂ:=if hz:z∈B then e.symm ⟨z,hz⟩ else 0
theorem C_cont:Continuous C:=continuous_subtype_val.comp e.continuous
theorem C_inj:Injective C:=fun _ _ h=>e.injective (Subtype.ext h)
theorem C_mem(z:ℂ):C z∈B:=(e z).property
theorem E_C(z:ℂ):E (C z)=z:=by
  rw [E,dif_pos (C_mem z)]
  exact e.symm_apply_apply z
theorem C_E {z:ℂ}(hz:z∈B):C (E z)=z:=by
  rw [E,dif_pos hz]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
theorem E_cont:ContinuousOn E B:=by
  rw [continuousOn_iff_continuous_domRestrict]
  have he:((B).domRestrict E)=(e.symm:↥B→ℂ):=by ext x; simp [E,x.property,Set.domRestrict]
  rw [he]
  exact e.symm.continuous

/-- Compression preserves the literal full nature of a compact
hole, including the part of its exterior outside the compressed
disk. No connectedness assumption on that exterior is silently
added. -/
theorem actual_compressed_full {K:Set ℂ}(hK:IsCompact K)(hNe:K.Nonempty)
    (hFull:IsPreconnected Kᶜ):IsPreconnected (C ''K)ᶜ:=by
  let K':=C ''K
  have hK'c:IsCompact K':=hK.image C_cont
  have hK'b:K'⊆B:=by rintro _ ⟨w,hw,rfl⟩;exact C_mem w
  obtain ⟨x,hx,hMax⟩:=hK'c.exists_isMaxOn (hNe.image C) continuous_norm.continuousOn
  have hx1:‖x‖<1:=mem_ball_zero_iff.mp (hK'b hx)
  let r:ℝ:=(‖x‖+1)/2
  have hR:0<r:=by dsimp [r];positivity
  have hr1:r<1:=by dsimp [r];linarith
  have hKr:K'⊆ball 0 r:=fun z hz=>mem_ball_zero_iff.mpr
    (lt_of_le_of_lt (hMax hz) (by dsimp [r];linarith))
  have hEq:C ''Kᶜ=B\K':=by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨C_mem w,?_⟩
      rintro ⟨u,hu,he⟩
      exact hw (C_inj he ▸ hu)
    · intro hz
      refine ⟨E z,?_,C_E hz.1⟩
      intro h
      exact hz.2 ⟨E z,h,C_E hz.1⟩
  have hPc:IsPreconnected (B\K'):=hEq ▸ hFull.image C C_cont.continuousOn
  have hOut:IsPreconnected (ball (0:ℂ) r)ᶜ:=by
    rw [←interior_closedBall (0:ℂ) hR.ne',←closure_compl]
    exact (TauCeti.isPathConnected_compl_closedBall (by simp [Complex.rank_real_complex]) (0:ℂ) r).isConnected.isPreconnected.closure
  have hNorm:‖(r:ℂ)‖=r:=by rw [norm_real,Real.norm_of_nonneg hR.le]
  have hOutPt:(r:ℂ)∈(ball (0:ℂ) r)ᶜ:=by
    intro h;have :=mem_ball_zero_iff.mp h;linarith
  have hInPt:(r:ℂ)∈B\K':=⟨mem_ball_zero_iff.mpr (by rwa [hNorm]),fun h=>hOutPt (hKr h)⟩
  have hAll:IsPreconnected ((B\K')∪(ball (0:ℂ) r)ᶜ):=
    IsPreconnected.union _ hInPt hOutPt hPc hOut
  have hSets:(B\K')∪(ball (0:ℂ) r)ᶜ=K'ᶜ:=by
    ext z;constructor
    · rintro (hz|hz)
      · exact hz.2
      · exact fun h=>hz (hKr h)
    · intro hz
      by_cases hh:z∈B
      · exact Or.inl ⟨hh,hz⟩
      · exact Or.inr (fun h=>hh ((ball_subset_ball hr1.le) h))
  exact hSets ▸ hAll

theorem actual_compressed_exterior {n:ℕ}(K:Fin n→Set ℂ)(z:ℂ):
    z∈(⋃i,K i)ᶜ↔C z∈physicalDomain B (fun i=>C ''K i):=by
  constructor
  · intro hz
    refine ⟨C_mem z,?_⟩
    intro h
    obtain ⟨i,w,hw,he⟩:=mem_iUnion.mp h
    exact hz (mem_iUnion.mpr ⟨i,C_inj he ▸ hw⟩)
  · intro hz
    intro h
    obtain ⟨i,hi⟩:=mem_iUnion.mp h
    exact hz.2 (mem_iUnion.mpr ⟨i,mem_image_of_mem C hi⟩)

theorem actual_expand_exterior {n:ℕ}(K:Fin n→Set ℂ){z:ℂ}
    (hz:z∈physicalDomain B (fun i=>C ''K i)):E z∈(⋃i,K i)ᶜ:=by
  apply (actual_compressed_exterior K _).mpr
  rwa [C_E hz.1]

/-- A true canonical system of the whole original complement,
transported by one fixed homeomorphism. Its source holes are actual
compact images, and every canonical low collar exhausts the
corresponding physical hole. -/
theorem actual_compressed_end_system {n:ℕ}(hn:2≤n)(K:Fin n→Set ℂ)
    (hK:∀i,IsCompact (K i))(hConn:∀i,IsPreconnected (K i))
    (hFull:∀i,IsPreconnected (K i)ᶜ)(hNon:∀i,(K i).Nontrivial)
    (hDis:Pairwise (Disjoint on K)):
    ∃(P:Option (Fin n)→ℂ→ℂ)(h:Option (Fin n)→ℝ),
      Sys (physicalDomain B (fun i=>C ''K i)) (physicalF B (fun i=>C ''K i)) P h∧
      EndExhaustion (U:=B) (K:=fun i=>C ''K i) P h:=by
  let K':Fin n→Set ℂ:=fun i=>C ''K i
  have hK'c:∀i,IsCompact (K' i):=fun i=>(hK i).image C_cont
  have hK's:∀i,K' i⊆B:=by intro i z hz;obtain ⟨w,hw,rfl⟩:=hz;exact C_mem w
  have hK'd:∀i j,i≠j→Disjoint (K' i) (K' j):=by
    intro i j hij;apply disjoint_left.mpr
    rintro z ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
    exact disjoint_left.mp (hDis hij) ha (C_inj he ▸ hb)
  let L:PhysicalHoles B K':=⟨hn,isOpen_ball,hK'c,hK's,hK'd⟩
  have hConn':∀i,IsPreconnected (K' i):=fun i=>(hConn i).image C C_cont.continuousOn
  have hFull':∀i,IsPreconnected (K' i)ᶜ:=fun i=>actual_compressed_full (hK i) (hNon i).nonempty (hFull i)
  have hNon':∀i,(K' i).Nontrivial:=by
    intro i
    obtain ⟨x,hx,y,hy,hxy⟩:=hNon i
    exact ⟨C x,mem_image_of_mem C hx,C y,mem_image_of_mem C hy,fun h=>hxy (C_inj h)⟩
  obtain ⟨P,h,H,_,Ex,_,_⟩:=actual_physical_end_system L Metric.isBounded_ball
    ((convex_ball _ _).isSimplyConnected (nonempty_ball.2 one_pos)) hConn' hFull' hNon'
  exact ⟨P,h,H,Ex⟩
end GeneralMultibrot.ActualPrimitivePeripheralCompressedSystem
#print axioms GeneralMultibrot.ActualPrimitivePeripheralCompressedSystem.actual_compressed_end_system
