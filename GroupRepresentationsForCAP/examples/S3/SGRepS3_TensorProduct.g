#! @Chapter Skeletal Category of group representations
#! @Section Examples and Tests

#! @Example
LoadPackage( "GroupRepresentationsForCAP", false );
#! true

QQ := HomalgFieldOfRationalsInSingular();;
S3 := SymmetricGroup( 3 );;
SGReps := SkeletalCategoryOfGroupRepresentations( S3, QQ : no_precompiled_code := true );;

irr := UnderlyingIrreducibleCharacters( SGReps );;

x_triv := TensorUnit( SGReps );;
x_sgn := ObjectConstructor( SGReps, [ 1, [ 1 ], [ 1 ] ] );;
x_std := ObjectConstructor( SGReps, [ 1, [ 2 ], [ 1 ] ] );;

x_perm := DirectSum( x_triv, x_std );;
x_sgn_std := DirectSum( x_sgn, x_std );;
A2_x_perm := TensorProductOnObjects( x_sgn_std, x_perm );;
Display( A2_x_perm );


matrix_2 := HomalgMatrix( [ [ ] ], 1, 0, QQ );;
matrix_3 := HomalgMatrix( [ [ 3 ] ], 1, 1, QQ );;
matrices_triple := [ 2, [ 2, 3 ], [ matrix_2, matrix_3 ] ];;

mor := MorphismConstructor( SGReps, x_perm, matrices_triple, x_triv );;
k_emb := KernelEmbedding( mor );
Display( k_emb );


id_x_sgn := IdentityMorphism( x_sgn );
mor_x_id_x_sgn := TensorProductOnMorphisms( mor, id_x_sgn );
Display( mor_x_id_x_sgn );
#! Component: (1)
#! 
#! 3
#! 
#! ------------------------
#! Component: (2)
#! 
#! (an empty 1 x 0 matrix)
#! 
#! ------------------------
Display( Source( mor_x_id_x_sgn ) );
#! χ₁⊕χ₂
k := KernelObject(  mor_x_id_x_sgn );
Display( k );
#! χ₂
k_emb := KernelEmbedding( mor_x_id_x_sgn );
Display( k_emb );
#! Component: (1)
#! 
#! (an empty 0 x 1 matrix)
#! 
#! ------------------------
#! Component: (2)
#! 
#! 1
#! 
#! ------------------------

###############################################################################
# Compute the second layer
# 𝚲²(χ_perm ⊕ χ_triv) = 𝚲²(χ_perm) ⊕
#                       [𝚲¹(χ_perm) ⊕ 𝚲¹(χ_triv)] ⊕
#                       𝚲²(χ_triv)
###############################################################################

# 𝚲²(χ_perm)
x_perm_power_2 := ExteriorPower( SGReps, x_perm, 2 );;
Display( x_perm_power_2 );
#! χ₁⊕χ₂

# 𝚲¹(χ_perm) ⊕ 𝚲¹(χ_triv)
x_perm_triv := DirectSum( x_triv, x_std );;
Display( x_perm_triv );
#! χ₂⊕χ₃

# 𝚲²(χ_triv)
x_triv_power_2 := ExteriorPower( SGReps, x_triv, 2 );;
Display( x_triv_power_2 );
#! 0

# Compute the third layer 𝚲³(χ_perm ⊕ χ_triv)

x_perm_power_3 := ExteriorPower( SGReps, x_perm, 3 );;
Display( x_perm_power_3 );
#! χ₁


#! @EndExample
