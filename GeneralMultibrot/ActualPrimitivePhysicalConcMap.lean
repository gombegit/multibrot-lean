/- Map the exact ordered physical Conc through a marking which is
continuous only on the actual tested exterior, not through an
imaginary continuous extension across the compact cores. Every raw
path and connector is proved to lie in that region. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalConcDetour
@[expose] public section
noncomputable section
open Set Topology Function
open scoped Classical
open GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitivePhysicalConcDetour
namespace GeneralMultibrot.ActualPrimitivePhysicalConcMap
set_option maxHeartbeats 2500000
local notation "I₀"=>unitInterval
variable {X:Set ℂ}{f:ℂ→ℂ}(hf:ContinuousOn f X)

def mapPath (a:C(I₀,ℂ)):C(I₀,ℂ):=
  if h:∀t,a t∈X then ⟨f ∘ a,hf.comp_continuous a.continuous h⟩ else ContinuousMap.const I₀ 0

theorem mapPath_apply(a:C(I₀,ℂ))(ha:∀t,a t∈X)(t:I₀):
    mapPath hf a t=f (a t):=by
  rw [mapPath,dif_pos ha];rfl

theorem actual_conc_map_on {J:Set ℂ}{L:List C(I₀,ℂ)}{a:C(I₀,ℂ)}
    (hC:Conc J L a)(hJ:J⊆X)(hL:∀g∈L,∀t,g t∈X):
    Conc (f ''J) (L.map (mapPath hf)) (mapPath hf a):=by
  induction hC with
  |single a=>exact Conc.single _
  |cons a e b L h1 h2 he hb ih=>
    have haX:∀t,a t∈X:=hL a (by simp)
    have heX:∀t,e t∈X:=fun t=>hJ (he t)
    have hLX:∀g∈L,∀t,g t∈X:=fun g hg=>hL g (by simp [hg])
    have hbX:∀t,b t∈X:=actual_conc_all_maps hb hJ hLX
    have hAll:∀t,glue a e b h1 h2 t∈X:=actual_conc_all_maps (Conc.cons a e b L h1 h2 he hb) hJ hL
    have he1:mapPath hf a 1=mapPath hf e 0:=by rw [mapPath_apply hf a haX,mapPath_apply hf e heX,h1]
    have he2:mapPath hf e 1=mapPath hf b 0:=by rw [mapPath_apply hf e heX,mapPath_apply hf b hbX,h2]
    have hEq:mapPath hf (glue a e b h1 h2)=glue (mapPath hf a) (mapPath hf e) (mapPath hf b) he1 he2:=by
      ext t
      rw [mapPath_apply hf _ hAll]
      change f (g3 a e b (3*(t:ℝ)-1))=g3 (mapPath hf a) (mapPath hf e) (mapPath hf b) (3*(t:ℝ)-1)
      unfold g3
      split_ifs
      · exact (mapPath_apply hf a haX _).symm
      · exact (mapPath_apply hf e heX _).symm
      · exact (mapPath_apply hf b hbX _).symm
    rw [List.map_cons,hEq]
    exact Conc.cons _ _ _ _ he1 he2 (fun t=>by rw [mapPath_apply hf e heX];exact mem_image_of_mem f (he t)) (ih hLX)
end GeneralMultibrot.ActualPrimitivePhysicalConcMap
#print axioms GeneralMultibrot.ActualPrimitivePhysicalConcMap.actual_conc_map_on
